module

public import GIReduce.Bound.LogSquared.Series.Price

@[expose] public section

/-!
# Separate allowances for work and recursive requests
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

variable (r : Rates) (W : ℕ)
def workLimit := max W (max (4*fee) (Labels.effort r W fee))
def callLimit := max W (Factors.calls r W)

variable {W} (hw : 16 ≤ W)
include hw

theorem workReserve : Reserve .work r W fee (workLimit fee r W) := by
  have ht : 4*fee ≤ workLimit fee r W :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hu := (Nat.le_mul_of_pos_left fee (by decide : 0 < 4)).trans ht
  exact ⟨hw.trans (le_max_left _ _), le_max_left _ _, hu, ht, hu,
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem callReserve : Reserve .calls r W fee (callLimit r W) := by
  have ht : 16 ≤ callLimit r W := hw.trans (le_max_left _ _)
  exact ⟨ht,le_max_left _ _,Nat.zero_le _,(by decide : 3 ≤ 16).trans ht,
    (by decide : 1 ≤ 16).trans ht,le_max_right _ _⟩


end GI.LogSquared.Wide.Series
end
