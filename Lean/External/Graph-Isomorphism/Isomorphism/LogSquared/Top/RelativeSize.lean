module

public import Isomorphism.LogSquared.Top.RelativeRun
public import GIReduce.Bound.LogSquared.VectorEntry.Service

@[expose] public section

/-!
# Charging relative coordinate work at the original frame
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Top.RelativeLeaf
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

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open scoped GI.LogSquared.Positions.Mixed.Chart

def power (e : ℕ) := Track.Child.sizePower e * 10 * 39
def required (e : ℕ) := power e * 12 * (rowsPower + 1) * 14

theorem packet (j : Internal d) (h : required e ≤ w) :
    room (VectorEntry.size j e) ^ 14 ≤ Origin.size j w w := by
  rw [room,VectorEntry.size,Cost.extent,Origin.size,← mul_pow,← pow_mul _ _ 10,
    ← pow_mul _ _ 39,← pow_mul _ _ 12,← pow_mul _ _ (rowsPower + 1),← pow_mul _ _ 14]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by omega)
    ((by decide : 0 < 16).trans_le j.min_measure)) (h.trans (Nat.le_add_right _ _))

theorem size_power (j : Internal d) (e : ℕ) : VectorEntry.size j e = Cost.limit j (power e) := by
  rw [VectorEntry.size,Cost.extent,Cost.limit,power,← pow_mul _ _ 10,← pow_mul _ _ 39]

def rate (e a b : ℕ) := a + (power e * 2) * b

theorem reprice (j : Internal d) (e a b : ℕ) :
    LogSquaredBudget a b (VectorEntry.size j e) d ≤ Cost.workFee j (rate e a b) := by
  have hn := j.min_measure.trans (Cost.room j e)
  have hs : 2 ≤ VectorEntry.size j e :=
    ((by decide : 2 ≤ 16).trans hn).trans ((Nat.le_self_pow (by decide : 10 ≠ 0) _).trans
      (Nat.le_self_pow (by decide : 39 ≠ 0) _))
  have hy := Size.add hs (Size.one (le_refl _)) (Size.one hs)
  have hx : VectorEntry.size j e ≤ Cost.workFee j (power e) :=
    (size_power j e).le.trans (Focused.Early.below _ _)
  have hp := hy.trans (LogSquaredBudget.power hx 2)
  rw [LogSquaredBudget.scale]
  have ht : (Scales.mk d).P^a ≤ LogSquaredBudget a a j.measure d := by
    rw [LogSquaredBudget.scale]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact LogSquaredBudget.product ht (LogSquaredBudget.power hp b)

end GI.LogSquared.Wide.Top.RelativeLeaf
end
