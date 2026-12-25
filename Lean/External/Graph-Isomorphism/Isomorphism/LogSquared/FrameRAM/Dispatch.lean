module

public import Isomorphism.LogSquared.FrameRAM.Entry

@[expose] public section

/-! # Run the zero and small terminal cases before a recursive step -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I}

theorem Entry.dispatch (h : Entry Γ a l)
    (small : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Entry Δ (a ∘ e) (fun i => l (e i)) →
      (∀ i, 0 < (a (e i)).v.d) → (∀ i, (a (e i)).v.active ≤ (a (e i)).z.M) →
      Solved Δ (a ∘ e))
    (more : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Entry Δ (a ∘ e) (fun i => l (e i)) →
      (∀ i, 0 < (a (e i)).v.d) → (∀ i, (a (e i)).z.M < (a (e i)).v.active) →
      Solved Δ (a ∘ e)) :
    Solved Γ a := by
  apply solvedSplit (bit_isZero h.toData.dimension)
  · exact (h.toData.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩).null fun i => i.property
  let β := {i // (a i).v.d ≠ 0}
  let Δ := Γ.reindex (@Subtype.val α (fun i => (a i).v.d ≠ 0))
  have u := h.pull (Δ := Δ) (e := @Subtype.val α (fun i => (a i).v.d ≠ 0))
    ⟨id,fun _ _ => rfl⟩
  apply solvedSplit (u.toWeights.stop u.cutoff)
  · have v := u.pull (e := @Subtype.val β (fun i => (a i.val).v.active ≤ (a i.val).z.M))
      (Δ := Δ.reindex _) ⟨id,fun _ _ => rfl⟩
    let T := {i : β // (a i.val).v.active ≤ (a i.val).z.M}
    exact small (β := T) (Δ := Δ.reindex Subtype.val) (e := fun i => i.val.val) ⟨id,fun _ _ => rfl⟩ v
      (fun i => Nat.pos_of_ne_zero i.val.property) (fun i => i.property)
  let γ := {i : β // ¬ (a i.val).v.active ≤ (a i.val).z.M}
  have inc : Inclusion Γ (Δ.reindex (fun i : γ => i.val)) (fun i : γ => i.val.val) :=
    ⟨id,fun _ _ => rfl⟩
  exact more inc (h.pull inc) (fun i => Nat.pos_of_ne_zero i.val.property)
    (fun i => Nat.lt_of_not_ge i.property)

theorem Entry.run (h : Entry Γ a l)
    (passive : ∀ i, Group.IsSolvable (perm (a i).v.q.incl).toPerm.range)
    (more : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      Entry Δ (a ∘ e) (fun i => l (e i)) →
      (∀ i, 0 < (a (e i)).v.d) → (∀ i, (a (e i)).z.M < (a (e i)).v.active) →
      Solved Δ (a ∘ e)) :
    Solved Γ a := by
  refine h.dispatch ?_ more
  intro β Δ e inc v _ small
  exact v.toData.terminal (fun i => passive (e i)) v.toSites.test small v.cap (fun _ => le_rfl)

end Node

end GI.LogSquared.FrameRAM
end
