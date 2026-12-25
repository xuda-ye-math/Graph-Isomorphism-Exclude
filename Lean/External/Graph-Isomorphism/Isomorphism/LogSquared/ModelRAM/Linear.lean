module

public import Isomorphism.LogSquared.ModelRAM.Pool

@[expose] public section

/-! # Readable tables for general and special linear groups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

theorem Space.general (s : Space Γ u m) (pos : ∀ i, 0 < m i)
    {I : α → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (e : ∀ i, Fin (m i) ≃ I i) :
    Archive.Visible Γ (fun i g => (u i).matrix (unlabel (e i) g))
      (fun i => (ambient (u i).table (e i)).rows) := by
  apply Archive.Records.congr (s.nonsingular pos)
  intro i
  dsimp only
  rw [← general_rows (u i).table (e i),List.map_map]
  rfl

theorem Space.linear (s : Space Γ u m) (pos : ∀ i, 0 < m i) :
    Archive.Visible Γ (fun i g => (u i).matrix g.val)
      (fun i => (special (u i).table (m i)).rows) := by
  apply Archive.Records.congr (s.unimodular pos)
  intro i
  dsimp only
  rw [← special_rows (u i).table (m i),List.map_map]
  rfl

end GI.LogSquared.Wide.Wire.ModelPlay
end
