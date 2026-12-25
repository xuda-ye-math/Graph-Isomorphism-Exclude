module

public import GIReduce.Bound.LogSquared.Equations.Short

@[expose] public section

/-!
# A common measure for the original and copied elementary jobs
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable (main : GI.CFSG) (y : Track.Ticket R e)
include main in
theorem regular : y.job.measure ≤ Cost.extent j e ^ 10 :=
  (Cost.extent_size main y).trans (Nat.le_self_pow (by decide) _)

include main in
theorem copied (z : GeneratorCoset y.frame.Fiber) :
    (y.frame.originalPair z).measure ≤ Cost.extent j e ^ 10 := by
  have he := Cost.extent_size main y
  have hn := y.job.min_measure.trans he
  have hd := y.job.degree_le_measure.trans he
  apply (y.frame.original_size z).trans
  have hm : 2*y.job.degree+2 ≤ (Cost.extent j e)^2 := by
    nlinarith
  exact (Nat.pow_le_pow_left hm 5).trans_eq (Nat.pow_mul _ 2 5).symm

def amount (e : ℕ) := Child.sizePower e * 131

variable (hg : g.measure ≤ Cost.extent j e ^ 10)
include hg in
theorem raw (hd : 5 ≤ d) :
    (g.single hd).measure + 2 ≤ Cost.workFee j (amount e) := by
  have h₂ := (by decide : 2 ≤ 16).trans (j.min_measure.trans (Cost.room j e))
  have hh := (g.single_size hd).trans (Nat.pow_le_pow_left hg 13)
  rw [← Nat.pow_mul] at hh
  have hb := Size.add h₂ hh (Size.up h₂ (Size.one h₂) (by decide : 1 ≤ 10*13))
  exact hb.trans (LogSquaredBudget.power (Cost.extent_paid j e) 131)

def rate (e a b : ℕ) := a + amount e * b

include hg in
theorem reprice (hd : 5 ≤ d) (a b : ℕ) :
    LogSquaredBudget a b (g.single hd).measure d ≤ Cost.workFee j (rate e a b) := by
  rw [LogSquaredBudget.scale]
  have hs : (Scales.mk d).P^a ≤ LogSquaredBudget a a j.measure d := by
    rw [LogSquaredBudget.scale]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  exact LogSquaredBudget.product hs (LogSquaredBudget.power (raw hg hd) b)


end GI.LogSquared.Wide.Equations
end
