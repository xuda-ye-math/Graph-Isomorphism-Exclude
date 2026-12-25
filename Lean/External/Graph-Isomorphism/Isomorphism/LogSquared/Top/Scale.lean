module

public import Isomorphism.LogSquared.Top.Source

@[expose] public section

/-!
# A polynomial envelope for the refined coordinate table
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

def rowsPower := 132 + widthPower
def requirement (e : ℕ) := Child.sizePower e * rowPower * (rowsPower + 1) * 14
def capacity (j : Internal d) (e : ℕ) := rowsBound j e ^ (rowsPower + 1)

theorem packet (j : Internal d) (h : requirement e ≤ w) :
    capacity j e ^ 14 ≤ Origin.size j w w := by
  rw [capacity,rowsBound,Cost.extent,Origin.size,← mul_pow,← pow_mul,← pow_mul,← pow_mul]
  simp only [← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (h.trans (Nat.le_add_right _ 2))

theorem lower (j : Internal d) (e : ℕ) :
    16 ≤ rowsBound j e ∧ rowsBound j e + 1 ≤ capacity j e ∧
    rowsBound j e ^ rowsPower + 1 ≤ capacity j e := by
  have h := j.min_measure.trans (Cost.room j e)
  have hm : 16 ≤ rowsBound j e := h.trans (Nat.le_self_pow
    (show rowPower ≠ 0 by unfold rowPower; omega) _)
  have h₂ := (by decide : 2 ≤ 16).trans hm
  have h₁ := (by decide : 1 ≤ 16).trans hm
  have hr := Size.add h₂ (le_refl (rowsBound j e ^ rowsPower)) (Nat.one_le_pow _ _ h₁)
  exact ⟨hm,(Nat.succ_le_succ (Nat.le_self_pow
    (show rowsPower ≠ 0 by unfold rowsPower; omega) _)).trans hr,hr⟩

omit [DecidableEq P] in
theorem weight : N.action.weight ≤ N.dimension := by
  rw [N.dimension_eq]
  exact N.action.weight_le


end GI.LogSquared.Wide.Top
end
