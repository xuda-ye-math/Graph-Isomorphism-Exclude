module

public import GITheory.Group.Height.Gap
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# A square-root estimate for alternating prices

The coefficient in the alternating logarithm is large, but the
minimum with the linear cap keeps the square-root coefficient smaller.
The argument uses integer fourth powers throughout.
-/

namespace GI.Height.Alternating

open GI.CFSG

variable {m : ℕ}

theorem factorial_lower (k : ℕ) : 2^(k+1) ≤ (k+2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ',show k+1+2 = k+2+1 by omega,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem bits_lower (hm : 5 ≤ m) : m ≤ 2 * orderBits m := by
  have hf := factorial_lower (m-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ m),pow_succ] at hf
  have hl : m-2 ≤ orderBits m :=
    Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hf)
  omega

theorem raw_le_bits (m : ℕ) : raw m ≤ orderBits m :=
  (raw_le_mass m).trans (min_le_left _ _)

theorem fourth (hm : 5 ≤ m) : raw m ^ 4 ≤ 2^2193 * Scale.fourth^3 * orderBits m := by
  have h := (raw_le_budget m).trans ((Nat.sub_le _ _).trans
    (Dyadic.upper (by omega : 2 ≤ m) coefficient_pos).le)
  have hk := (Binary.polynomial_le (Nat.log 2 m) 4).trans (Nat.mul_le_mul_left _
    ((Nat.pow_log_le_self 2 (by omega : m ≠ 0)).trans (bits_lower hm)))
  refine (Nat.pow_le_pow_left h 4).trans ?_
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ hk).trans
  rw [coefficient, mul_pow, Scale.cube_pow, ← pow_mul,
    ← mul_assoc _ 2 (orderBits m), ← pow_succ, mul_right_comm _ (orderBits m),
    ← mul_assoc, ← pow_add]

theorem square (hm : 5 ≤ m) : raw m ^ 2 ≤ 2^760 * Scale.fourth * orderBits m := by
  rcases le_total (orderBits m) (2^760 * Scale.fourth) with h|h
  · rw [pow_two]
    exact Nat.mul_le_mul ((raw_le_bits m).trans h) (raw_le_bits m)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_pow, pow_two (orderBits m), ← mul_assoc]
  have he : 2^2193 * Scale.fourth^3 ≤ (2^760 * Scale.fourth)^2 * orderBits m := by
    apply le_trans _ (Nat.mul_le_mul_left _ h)
    rw [← pow_succ, show 2+1 = 3 by decide, mul_pow, ← pow_mul]
    omega
  exact (fourth hm).trans (Nat.mul_le_mul_right _ he)

end GI.Height.Alternating


