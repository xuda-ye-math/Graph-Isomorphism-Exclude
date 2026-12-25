module

public import GIMachine.First.Meet.Formatter
public import GIMachine.First.Image.Lists
public import GIMachine.First.Image.Conditional
public import GIMachine.Window.Canonical
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Project

@[expose] public section

/-!
# Projecting the raw orbit answer and preserving its literal encoding

Compression in the chart uses the fast membership test. Its decisions
agree with the generic compression operation on numbered permutations.
The empty bit and the representative remain unchanged.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image GI.Faithful
open GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Quartic

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem pack (l : ∀ a, List (Perm (n a))) (r : ∀ a, Option (Perm (n a)))
    (hn : Num Γ n) (hl : PermList Γ l) (hr : PermList Γ (fun a => (r a).toList)) :
    Word Γ (fun a => Meet.tag ((r a).map fun g => ⟨compressGenerators (l a),g⟩)) := by
  apply (Word.iteEq hr.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append (hl.compressed hn) hr.data))).congr
  intro a
  dsimp only
  cases r a with
  | none => rfl
  | some g =>
    simp only [Option.toList_some,List.length_singleton,
      Nat.one_ne_zero,ite_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

theorem compress {b : ℕ} (l : List (Perm b)) :
    compressWith (Sift.fastMember (RightAction.ofPerm (MonoidHom.id (Perm b)))
      (List.finRange b)) l = compressGenerators l := by
  let π := RightAction.ofPerm (MonoidHom.id (Perm b))
  have hπ : Function.Injective π.toPerm := by
    unfold π
    rw [RightAction.toPerm_ofPerm]
    exact Function.injective_id
  have hw := Sift.fastMember_correct π hπ (List.finRange b) List.mem_finRange
  have he := Window.compress_map (MonoidHom.id (Perm b)) Function.injective_id hw
    groupMember_spec l
  simp only [MonoidHom.coe_id,List.map_id] at he
  exact he.symm

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} {x : Job M}
    {w : x.Seed} {i : w.Index} (C : w.Chart i)
    (hs : M.action.Simple) (hn : ¬ Principal M.action x.f) (v t : w.system.Component i)

def reps (w : x.Seed) (i : w.Index) (hs : M.action.Simple) (hn : ¬ Principal M.action x.f)
    (v : w.system.Component i) : List (w.labels.stabilizer i) := by
  letI := w.componentEq i
  let R := GI.Tables.Bounded.representatives (w.localAction i) v (w.localGens i) (workScale d)
  have hr : R.isSome := by
    apply Option.isSome_iff_ne_none.mpr
    intro h
    exact (Orbit.overflow _ _ _ h).not_ge
      ((w.local_bound i hs hn).trans (w.embeds_image i).aut_work)
  exact R.get hr

theorem reps_eq :
    letI := w.componentEq i
    GI.Tables.Bounded.representatives (w.localAction i) v (w.localGens i) (workScale d) =
      some (reps w i hs hn v) := by
  unfold reps
  exact (Option.some_get _).symm

theorem answer_eq :
    letI := w.componentEq i
    let R := reps w i hs hn v
    let l := Sift.schreierList (w.localAction i) v (w.localGens i) R
    let r := R.find? (fun g => decide ((w.localAction i).act v g = t))
    (C.directSolve hs hn v t).answer =
      (r.map C.map).map fun g => ⟨compressGenerators (l.map C.map),g⟩ := by
  let := w.componentEq i
  let R := reps w i hs hn v
  let l := Sift.schreierList (w.localAction i) v (w.localGens i) R
  let r := R.find? (fun g => decide ((w.localAction i).act v g = t))
  let π := RightAction.ofPerm (MonoidHom.id (Perm C.n))
  change ((r.map fun g => GeneratorCoset.mk l g).map (GeneratorCoset.project C.map)).map
      (fun z => GeneratorCoset.mk
        (compressWith (Sift.fastMember π (List.finRange C.n)) z.generators) z.rep) =
    (r.map C.map).map fun g => GeneratorCoset.mk (compressGenerators (l.map C.map)) g
  cases r with
  | none => rfl
  | some g =>
    exact congrArg (fun s => some (GeneratorCoset.mk s (C.map g))) (compress (l.map C.map))

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
