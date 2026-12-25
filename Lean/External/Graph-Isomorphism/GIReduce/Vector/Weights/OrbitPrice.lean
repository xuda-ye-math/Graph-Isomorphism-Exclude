module

public import GIReduce.Vector.Weights.Scale

@[expose] public section

/-!
# Orbit and roster size after charging the projected subgroup

The potential of the child is on the left. It is essential to keep
this factor until the entire recursive tree has been estimated.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

theorem position_price : W.D+1 ≤ 2^(11*z.cost) :=
  W.linear.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ z.quartic_le))

theorem batch_price (i : z.p.Index) : 2^(z.p.atRow i).card ≤ 2^(100001*z.cost) :=
  Nat.pow_le_pow_right (by decide) ((z.row_size (z.p.atRow_mem i)).trans z.level_time)

noncomputable def potential := W.A.potential z.T.group

theorem potential_pos : 0 < z.potential := W.A.positive _

theorem potential_bound : z.potential ≤ 2^(291*W.D) := W.A.bounded _

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
variable (i : z.p.Index) (q : z.N.Vector z.p i) (h : z.N.Valid z.p i q)
  (a : z.N.Coefficients z.p i q)

theorem translate_price :
    volume (Subset.action z.N.positions) ⊤ z.seed * (z.descend i q h a).potential ≤
      2^(100017*z.cost) * z.potential := by
  apply (z.orbit_child i q h a).trans
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul z.position_price (Nat.mul_le_mul z.entropy (z.batch_price i))).trans_eq ?_
  rw [← pow_add,← pow_add]
  rw [← add_mul,← add_mul]

theorem roster_price :
    z.p.points.length * (z.descend i q h a).potential ≤ 2^(1200017*z.cost) * z.potential := by
  apply (Nat.mul_le_mul_right _ z.row_count).trans
  rw [mul_right_comm]
  refine (Nat.mul_le_mul (z.translate_price i q h a) z.support_time).trans_eq ?_
  rw [mul_right_comm,← pow_add]
  rw [← add_mul]

end State
end GI.Position.Batches.Mixed.Vector
