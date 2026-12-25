module

public import Isomorphism.LogSquared.ReplayRAM.SpliceCount

@[expose] public section

/-! # Input access at the root and at a selected child -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Splice


open GI.RAM.First.Image
variable {α : Type} {Γ : Formula.Context α} {u : α → Bits} {d : α → List Item}

def Root (Γ : Formula.Context α) (d : α → List Item) (u : α → Bits) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    Plays Δ (fun i => (d (g i)).map Item.cell) (fun i => u (g i))

def ChildRead (Γ : Formula.Context α) (d : α → List Item) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {g : β → α}, Inclusion Γ Δ g →
    ∀ z : β → Item, (∀ i, z i ∈ d (g i)) → Word Δ (fun i => (z i).cell.1) →
      Plays Δ (fun i => (z i).inner) (fun i => (z i).cell.2)

theorem empty (h : Word Γ u) : Num Γ (fun i => bit (u i = [])) := by
  apply (h.length.iteLt (Num.const Γ 1) (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  cases u i with
  | nil => exact (bit_true rfl).symm
  | cons => exact (bit_false (by simp)).symm

theorem select {l : List Item} {w x y : Bits} {s : Script} (h : law l w x s y)
    (hx : x ≠ []) :
    ∃ z ∈ l, x = true :: z.cell.1 ∧ s = z.inner.map (tag [false]) ∧ y = z.cell.2 :=
  h.resolve_left (fun r => hx r.1)

theorem outside {l : List Item} {w x y : Bits} {s : Script} (h : law l w x s y)
    (hx : x = []) : s = (l.map Item.cell).map (tag [true,true]) ∧ y = w := by
  rcases h with h|⟨_,_,rfl,_⟩
  · exact h.2
  · contradiction

end Splice

end GI.LogSquared.Replay
end
