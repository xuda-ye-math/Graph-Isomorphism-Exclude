module

public import GIReduce.Vector.Weights.Child

@[expose] public section

/-!
# Numerical bounds at one weighted state

The first two estimates depend only on the initial plan. The remaining
estimates use the actual size of the selected set. The group potential
is separate from the additive cost of the step.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace Plan

omit [DecidableEq ι]

variable (W : Plan ι t)

theorem envelope : W.D+1 ≤ 2^(11*W.s.r) := by
  have hd : W.s.d+2 ≤ 2^W.s.r := Nat.le_pow_clog (by decide) _
  have h := W.size.trans (Nat.pow_le_pow_left (show W.s.d ≤ 2^W.s.r by omega) 10)
  rw [← pow_mul] at h
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (by have := W.s.r_pos; omega))

theorem small : t ≤ 100000*W.s.r^4 :=
  W.scale.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right W.s.r_pos (by decide)))

theorem linear : W.D+1 ≤ 2^(11*W.s.r^4) :=
  W.envelope.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))

theorem support : (W.D+1)^t ≤ 2^(1100000*W.s.r^4) := by
  refine (Nat.pow_le_pow_left W.envelope _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left _ W.scale).trans ?_
  rw [show 11*W.s.r*(100000*W.s.r^2) = 1100000*W.s.r^3 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right W.s.r_pos (by decide))

end Plan

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

theorem quartic_le : W.s.r^4 ≤ z.cost := Nat.le_add_left _ _

theorem seed_le : z.seed.card ≤ z.cost :=
  (Nat.le_mul_of_pos_right _ (height_pos z.level)).trans (Nat.le_add_right _ _)

theorem level_time : z.seed.card+t ≤ 100001*z.cost := by
  have := z.seed_le
  have := W.small.trans (Nat.mul_le_mul_left _ z.quartic_le)
  omega

theorem entropy : debit W.s.d z.goal z.active.card ≤ 2^(5*z.cost) := by
  unfold debit
  split
  next h =>
    have he := z.seed_spec.1
    rw [min_eq_left h] at he
    refine (target_entropy W.s.d z.level_spec.1).trans (Nat.pow_le_pow_right (by decide) ?_)
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ he).trans (Nat.le_add_right _ _))
  next => exact Nat.one_le_pow _ _ (by decide)

theorem support_time : (z.N.degree+1)^t ≤ 2^(1100000*z.cost) :=
  (Nat.pow_le_pow_left (Nat.add_le_add_right z.size 1) _).trans
    (W.support.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ z.quartic_le)))

end State
end GI.Position.Batches.Mixed.Vector
