module

public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Elementary bounds for choosing the underlying letters

A deliberately loose exponent avoids real logarithms. The first
comparison includes the potentially incomplete last block.
-/

namespace GI.Abelian.Letters

theorem choose_scale {n k : ℕ} (hk : k ≤ n/6) :
    n.choose k ≤ 2^(12*k) * (n/6).choose k := by
  by_cases h : n ≤ 12*k
  · exact (Nat.choose_le_two_pow n k).trans ((Nat.pow_le_pow_right (by decide) h).trans
      (Nat.le_mul_of_pos_right _ (Nat.choose_pos hk)))
  have h' : n ≤ 2^12 * (n/6+1-k) := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_left_comm k.factorial,
    ← Nat.descFactorial_eq_factorial_mul_choose,pow_mul]
  refine (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left h' _).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

theorem choose_add_le (n r s : ℕ) : n.choose (r+s) ≤ n.choose r * n.choose s := by
  have h := Nat.le_add_right r s
  apply (Nat.le_mul_of_pos_right _ (Nat.choose_pos h)).trans
  rw [Nat.choose_mul h,Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le _ _))

theorem choose_mul_le (n r k : ℕ) : n.choose (r*k) ≤ n.choose k ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (choose_add_le _ _ _).trans (Nat.mul_le_mul_right _ ih)

theorem choose_letters {n k : ℕ} (hk : k ≤ n/6) :
    n.choose (6*k) ≤ ((n/6).choose k * 2^k)^72 := by
  apply (choose_mul_le _ _ _).trans
  apply (Nat.pow_le_pow_left (choose_scale hk) _).trans
  rw [Nat.mul_comm (2^(12*k)) _,mul_pow]
  rw [mul_pow,← pow_mul,← pow_mul]
  rw [show k*72 = 12*k*6 by omega]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.choose_pos hk) (by decide))

end GI.Abelian.Letters
