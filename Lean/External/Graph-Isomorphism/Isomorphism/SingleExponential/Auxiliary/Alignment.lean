module

public import Isomorphism.SingleExponential.Auxiliary.Comparison
public import Isomorphism.SingleExponential.Auxiliary.Letters

@[expose] public section

/-!
# Solving all transported requests in a mixed row

After evaluating the pure subgroup requests in the indicated order, shift
each reply by its own right tail. This realizes the original comparison
without enumerating the batch group. The small test in the last theorem
is imposed only on the pure subgroup.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Equalizer GI.Position.Batches.Mixed

namespace Comparison

variable (c : Comparison)

abbrev wire := Solvable.reply c.b.f c.reply.answer
abbrev request (r : c.b.M) := (c.slice.request r).job

def Uses (aux : Solver) : Prop :=
  @Eq (GI.Auxiliary.Solver.{0,0} (ZMod c.b.x.B.p)) c.aux (aux c.b.x.B.p)

theorem same {aux : Solver} (h : c.Uses aux) (r : c.b.M) :
    c.run r = (c.request r).call aux := by
  let := c.b.x.N.A.ambientEq
  exact congrArg (fun f : GI.Auxiliary.Solver.{0,0} (ZMod c.b.x.B.p) =>
    f (c.task (r.val*c.z)).input) h

end Comparison

variable {α : Type} {Γ : Context α} {c : α → Comparison} {aux : Solver}

structure Prepared (Γ : Context α) (c : α → Comparison) (aux : Solver) : Prop where
  display : Display Γ (fun i => (c i).slice)
  chosen : ∀ i, (c i).Uses aux

namespace Prepared

variable (h : Prepared Γ c aux)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) : Prepared Δ (c ∘ e) aux :=
  ⟨⟨h.display.visible.pull e k he,fun i => h.display.regular (e i),
    fun i => h.display.faithful (e i),h.display.shown.pull e k he,
    h.display.cap.pull e k he,h.display.source.pull e k he,h.display.target.pull e k he,
    h.display.tail.pull e k he⟩,fun i => h.chosen (e i)⟩

theorem reindex {β : Type} (e : β → α) : Prepared (Γ.reindex e) (c ∘ e) aux :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (m : α → ℕ) : Prepared (Γ.bindFin m) (c ∘ Sigma.fst) aux :=
  h.pull Sigma.fst some (fun _ _ => rfl)

set_option maxHeartbeats 700000 in
theorem assemble
    (w : Word (Γ.bindFin fun i => (c i).slice.reps.length) (fun z =>
      let j := (c z.1).request ((c z.1).slice.reps.get z.2)
      j.front (j.call aux))) :
    Word Γ (fun i => (c i).wire) := by
  let l := fun i => (c i).slice.reps
  let m := fun i => (l i).length
  let r := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  have hr : Word (Γ.bindFin m) (fun z => ((c z.1).request (r z)).front
      ((c z.1).run (r z))) :=
    w.congr fun z => congrArg ((c z.1).request (r z)).front
      ((c z.1).same (h.chosen z.1) (r z)).symm
  have ha := SplitRAM.merge (x := fun i => (c i).slice.full.job)
    (K := fun i => (c i).slice.H) (Y := fun i => (c i).b.I)
    (fun i => (c i).slice.split) (fun i => (c i).run)
    h.display.visible.total h.display.reps hr
  exact ha.congr fun i => congrArg (Solvable.reply (c i).b.f) (c i).merge.symm

theorem answer (hp : Physical aux) : Word Γ (fun i => (c i).wire) :=
  h.assemble (hp h.display.access)

theorem missing (hp : Physical aux) :
    Num Γ (fun i => bit ((c i).reply.answer = none)) :=
  Solvable.absent (fun i => (c i).b.f) (fun i => (c i).reply.answer) (h.answer hp)

omit h in
theorem small (h : Prepared Γ c scan) (k : ℕ)
    (hb : ∀ i, Nat.card (c i).slice.H ≤ 2 ^ (k*(c i).b.I.card)) :
    Word Γ (fun i => (c i).wire) := by
  apply h.assemble
  let l := fun i => (c i).slice.reps
  let m := fun i => (l i).length
  let x := fun z : Σ i, Fin (m i) => (c z.1).request ((l z.1).get z.2)
  have w := h.display.access.small k (fun z => (hb z.1).trans_eq
    (congrArg (fun n => 2 ^ (k*n)) ((c z.1).slice.letters ((l z.1).get z.2)).symm))
  have a := forget_word (x := x) h.display.access.size (fun z => (x z).physical scan) w
  exact a.congr fun z => congrArg (Solvable.reply (x z).u) ((x z).physical_projects scan)

end Prepared

end GI.RAM.Auxiliary.SingleExponential.Mixed
