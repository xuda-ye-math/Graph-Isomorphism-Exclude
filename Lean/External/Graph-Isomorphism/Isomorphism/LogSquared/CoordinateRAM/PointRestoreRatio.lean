module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreByRoster

@[expose] public section

/-! # Compare orbit images by testing the right quotient on one mark -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
variable {G Z : α → Type} [∀ i, Group (G i)] {n : α → ℕ}

theorem pointMatches (u : ∀ i, G i →* Perm (n i)) (hn : Num Γ n)
    (ρ : ∀ i, RightAction (G i) (Z i)) (v : ∀ i, Z i)
    (test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => u (e i) (g i)) →
        Num Δ (fun i => bit (g i ∈ (ρ (e i)).stabilizer (v (e i))))) :
    Seed.Matches Γ ρ v u := by
  intro β Δ e p hp g z hg hz
  have n' := hn.pull e p hp
  have w : Scan.Table Δ (fun i => u (e i) (g i * (z i)⁻¹)) :=
    Word.congr (hg.mul (hz.inv n') n') fun i => by dsimp only; rw [map_mul,map_inv]
  apply (test (e := e) ⟨p,hp⟩ _ w).congr
  intro i
  apply congrArg bit
  apply propext
  change (ρ (e i)).act (v (e i)) (g i * (z i)⁻¹) = v (e i) ↔ _
  rw [RightAction.act_mul,RightAction.act_eq_iff _ _ _ (z i)⁻¹,inv_inv,eq_comm]

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
