module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Batch

@[expose] public section

/-!
# Sending translated entries and replaying the batch

The archived cosets are read using their original indices even
when two payloads agree. A caller combines the subgroup replies
before the common tail of the enclosing frame is restored.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open Adaptive First.Quartic.Inflation Affine.Mixed GI.Position.BudgetTest
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

namespace Schedule

variable {c : ℕ}

variable {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {f : entries.Steps c} (a : ∀ i, Part (w i))
    (s : ∀ i, Schedule (w i).j.p (w i).x.K (w i).j.dimension c)
    (finish : ∀ i, (s i).Replies → Nonfull (a i).q.goal)
    (v : Site.Input f Γ w d) (h : Inputs Γ (fun i => (a i).q) s)

include v h in
theorem send (j : ∀ i, Fin (s i).n) (hj : Num Γ (fun i => (j i).val)) :
    Visible (entries.encoding f) Γ (fun i => ((s i).issue (a i) (j i)).val) := by
  have u := h.get (e := id) ⟨id,fun _ _ => rfl⟩ j hj
  refine ⟨v.frame.degree,v.frame.budget,(Word.bit Γ true).append u.payload,v.frame.forest,?_⟩
  apply ((Word.bit Γ true).append (Word.append u.labels (Scan.Table.identity v.frame.degree))).congr
  intro i
  let b := ((s i).pending (a i) (j i)).e
  change _ = true :: ((Codec.permutation _).list.put (b.listed.map b.u) ++
    (Codec.permutation _).put (b.u 1))
  rw [map_one]
  rfl

theorem archive (log : BatchRAM.Replies (entries.contract f) Γ (x := fun i => (w i).parent)
    (fun i => (s i).batch (a i) (finish i))) :
    Returned Γ (fun i => (a i).q) s (fun i => (s i).returned (a i) f) := by
  constructor
  intro β Δ e k j hj
  have r : BatchRAM.Replies (entries.contract f) Δ (x := fun i => (w (e i)).parent)
      (fun i => (s (e i)).batch (a (e i)) (finish (e i))) := log.pull e k.port k.value
  exact BatchRAM.get r j hj

include v h in
theorem handles
    (back : ∀ {β : Type} (e : β → α) (r : ∀ i, (s (e i)).Replies),
      Returned (Γ.reindex e) (fun i => (a (e i)).q) (fun i => s (e i)) r →
      Word (Γ.reindex e) (fun i => Solvable.reply (a (e i)).q.u (finish (e i) (r i)).answer)) :
    Site.Handles f Γ w (fun i => (s i).task (a i) (finish i)) := by
  refine HandlesInstruction.batch (entries.encoding f) (x := fun i => (w i).parent)
    (fun i => (s i).batch (a i) (finish i)) h.count ?_ ?_
  · intro β e j hj
    exact (send (fun i => a (e i)) (fun i => s (e i)) (v.reindex e)
      (h.weaken ⟨id,fun _ _ => rfl⟩) j hj).compare
  intro β e log
  let r := fun i => (s (e i)).returned (a (e i)) f
  have res := back e r (archive (fun i => a (e i)) (fun i => s (e i))
    (fun i => finish (e i)) log)
  have z := Return.restore (p := fun i => (w (e i)).j.charged) (fun i => (w (e i)).x)
    (fun i => (finish (e i) (r i)).weaken (a (e i)).keeps)
    (v.frame.degree.reindex e) (v.frame.coset.reindex e) res
  exact z.congr fun i => (Relay.verdict_eq (w (e i)).parent
    ((s (e i)).back (a (e i)) (finish (e i)) (r i))).symm

end Schedule

end GI.RAM.Auxiliary.SingleExponential.Components
