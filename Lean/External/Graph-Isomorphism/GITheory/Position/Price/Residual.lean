module

public import GITheory.Position.Price.Forest
public import GITheory.Bound.Cost.Comparison

@[expose] public section

/-!
# The residual estimate from a priced position forest

The exponent 245 is uniform. The threshold is removed by comparing
integer t-th powers. No rounding error is accumulated along a path.
-/

namespace GI.Position.Forest

open Price

variable {S X ι : Type*} [Group S] [Finite S] [Fintype X] [Fintype ι]
  {D : Slots S X} (F : Forest D ι) (R : LocalAction D) {t : ℕ} {w : ι → ℕ}

theorem residual (hw : F.Allows R w) (P : F.Pricing w t)
    (ht : 0 < t) (h : Fintype.card X ≤ 2^t) (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ≤ 2^(245 * Fintype.card X) := by
  apply (Nat.pow_le_pow_iff_left ht.ne').mp
  rw [← pow_mul, show 245 * Fintype.card X * t = 245*t*Fintype.card X by ring]
  refine (F.five_bound R w t hw c).trans ?_
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (P.count h))
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => Nat.le_pow_clog (by decide) _)

theorem residual_log (hw : F.Allows R w) (P : F.Pricing w t)
    (ht : 0 < t) (h : Fintype.card X ≤ 2^t) (c : CompositionChain (S ⧸ D.kernel t)) :
    Real.logb 2 c.beta ≤ 245 * (Fintype.card X : ℝ) := by
  have he := c.beta_pos
  have hb := F.residual R hw P ht h c
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [show (245:ℝ)*Fintype.card X = ((245 * Fintype.card X : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast]
  exact_mod_cast hb

end GI.Position.Forest
