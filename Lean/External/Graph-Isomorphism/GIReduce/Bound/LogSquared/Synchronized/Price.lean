module

public import GIReduce.Bound.LogSquared.Synchronized.Action

@[expose] public section

/-!
# The projection, packed recovery and all three stages fit the original exponents
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open Stages Track.Cost
variable {d e a b m : ℕ} {j : Internal d}
theorem allowance {fee : ℕ} (hf : fee ≤ workFee j b) :
    fee + (fee + workFee j b + 3*stageWork j e a b) ≤ workFee j (coefficient e a b) := by
  let t := rate e a b
  let p := workFee j t
  have hi : Track.Child.sizePower e ≤ t := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hb : b ≤ t := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hp : 16 ≤ p := j.min_measure.trans
    ((room j e).trans ((extent_paid j e).trans (embed hi hi)))
  have hw : workFee j b ≤ p := embed hb hb
  have hr : Track.returnCost j e a ≤ p := extra_bound j e a b
  have hf₁ := hf.trans hw
  have hsmall : fee + (fee + workFee j b + 3*stageWork j e a b) ≤ 16 * p := by
    unfold stageWork
    omega
  have hlarge : p^2 ≤ workFee j (coefficient e a b) := by
    apply (LogSquaredBudget.power (show p ≤ LogSquaredBudget t t j.measure d from le_rfl) 2).trans
    exact embed (Nat.mul_le_mul_left t (by decide : 2 ≤ 15*640+2))
      (Nat.mul_le_mul_left t (by decide : 2 ≤ 15*640+2))
  exact hsmall.trans ((Nat.mul_le_mul_right p hp).trans (by rw [← sq]; exact hlarge))

theorem fourCalls : limit j m + 3 * limit j m ≤ limit j (Cost.requests e m) := by
  rw [Nat.add_comm,← Nat.succ_mul]
  have hp : 4 ≤ (d+2)*j.measure := (by decide : 4 ≤ 16).trans
    (j.min_measure.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
  apply (Nat.mul_le_mul_right _ hp).trans
  unfold limit
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by omega)
  unfold Cost.requests
  omega

theorem exponent_bound {x : ℕ} : x ≤ Early.exponent e x * (a+1) :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end GI.LogSquared.Wide.Synchronized
end
