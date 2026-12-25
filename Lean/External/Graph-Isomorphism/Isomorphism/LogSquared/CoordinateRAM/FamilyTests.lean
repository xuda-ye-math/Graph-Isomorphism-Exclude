module

public import Isomorphism.LogSquared.CoordinateRAM.TrialTables

@[expose] public section

/-! # Specialize natural stabilizer tests to the two concrete matrix presentations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open _root_.CFSG.Open
namespace MatrixPlay

variable {B : α → Format} [∀ i, Fintype (B i).K] {k q h : α → ℕ}
    (hk : ∀ i, 0 < k i) (hh : Num Γ h) (pos : ∀ i, 0 < h i)
include hk hh pos

theorem spTests (v : CoordinateTable Γ B (fun i => k i + k i)
    (fun i => sp (B i) (k i)) (fun i => symplecticMap (B i) (k i))) :
    let l := fun i => Readout.rows (B i).table (finSumFinEquiv (m := k i) (n := k i))
    let ts := fun i => MatrixSearch.labels (l i) (h i)
    Num Γ (fun i => (ts i).length) ∧
      TensorPlay.FixesItem (H := fun i => StatedSp (k i) (B i).K) Γ (fun i => (sp (B i) (k i)).rows) ts := by
  have big (i) : 1 < Fintype.card (Fin (k i) ⊕ Fin (k i) → (B i).K) := by
    have : Nonempty (Fin (k i)) := ⟨⟨0,hk i⟩⟩
    exact Fintype.one_lt_card
  exact searchTests (B := B) (I := fun i => Fin (k i) ⊕ Fin (k i))
    (m := fun i => k i + k i) (H := fun i => StatedSp (k i) (B i).K)
    (table := fun i => (sp (B i) (k i)).rows)
    (fun _ => finSumFinEquiv) v.space v.rows hh big pos

theorem suTests (v : CoordinateTable Γ B k
    (fun i => su (B i) (k i) (q i)) (fun i => unitaryMap (B i) (k i) (q i))) :
    let l := fun i => Readout.rows (B i).table (Equiv.refl (Fin (k i)))
    let ts := fun i => MatrixSearch.labels (l i) (h i)
    Num Γ (fun i => (ts i).length) ∧
      TensorPlay.FixesItem (H := fun i => StatedSU (k i) (q i) (B i).K) Γ (fun i => (su (B i) (k i) (q i)).rows) ts := by
  have big (i) : 1 < Fintype.card (Fin (k i) → (B i).K) := by
    have : Nonempty (Fin (k i)) := ⟨⟨0,hk i⟩⟩
    exact Fintype.one_lt_card
  exact searchTests (B := B) (I := fun i => Fin (k i)) (m := k)
    (H := fun i => StatedSU (k i) (q i) (B i).K)
    (table := fun i => (su (B i) (k i) (q i)).rows)
    (fun _ => Equiv.refl _) v.space v.rows hh big pos

end MatrixPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
