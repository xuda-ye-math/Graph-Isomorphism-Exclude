module

public import GIReduce.Bound.LogSquared.Stages.Extra
public import GIReduce.Bound.LogSquared.Wide.OrdinaryCount

@[expose] public section

/-!
# Common network exponents for preliminary work and requests
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}}
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

open Cost

def stageWork (j : Internal d) (e a b : ℕ) :=
  Track.returnCost j e a + workFee j b + workFee j b + workFee j b

theorem ordinaryRoom {fee : ℕ} (hf : fee ≤ workFee j b) :
    Track.returnCost j e a + fee + fee ≤ stageWork j e a b :=
  (Nat.add_le_add (Nat.add_le_add_left hf _) hf).trans (Nat.le_add_right _ _)

theorem matchingRoom : workFee j b ≤ stageWork j e a b := Nat.le_add_left _ _

theorem workRoom {fee : ℕ} (hf : fee ≤ workFee j b) :
    fee + (0 + 3*stageWork j e a b) ≤ workFee j (coefficient e a b) := by
  let t := rate e a b
  let p := workFee j t
  have hi : Child.sizePower e ≤ t := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hb : b ≤ t := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hp : 16 ≤ p := j.min_measure.trans
    ((room j e).trans ((extent_paid j e).trans (embed hi hi)))
  have hw : workFee j b ≤ p := embed hb hb
  have hr : Track.returnCost j e a ≤ p := extra_bound j e a b
  have hsmall : fee + (0 + 3*stageWork j e a b) ≤ 16 * p := by
    unfold stageWork
    omega
  have hlarge : p^2 ≤ workFee j (coefficient e a b) := by
    apply (LogSquaredBudget.power (show p ≤ LogSquaredBudget t t j.measure d from le_rfl) 2).trans
    exact embed (Nat.mul_le_mul_left t (by decide : 2 ≤ 15*640+2))
      (Nat.mul_le_mul_left t (by decide : 2 ≤ 15*640+2))
  exact hsmall.trans ((Nat.mul_le_mul_right p hp).trans (by rw [← sq]; exact hlarge))

theorem oneCall : 1 ≤ limit j m :=
  Nat.one_le_pow _ _ ((by decide : 1 ≤ 16).trans
    (j.min_measure.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2))))

theorem callsRoom : 3 * limit j m ≤ limit j (Cost.requests e m) := by
  have hp : 3 ≤ (d+2)*j.measure := (by decide : 3 ≤ 16).trans
    (j.min_measure.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < d+2)))
  apply (Nat.mul_le_mul_right _ hp).trans
  unfold limit
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by omega)
  unfold Cost.requests
  omega

end GI.LogSquared.Wide.Stages
end
