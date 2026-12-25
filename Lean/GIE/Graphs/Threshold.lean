module

public import GIModel.LogSquared

@[expose] public section

/-! # The fifth-power search and conversion to an excluded-order budget -/

namespace GIE.Threshold

theorem clog_power (h k t : ℕ) (ht : t + 2 ≤ (h + 2) ^ k) :
    Nat.clog 2 (t + 2) ≤ k * Nat.clog 2 (h + 2) := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.le_trans ht (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (h + 2)) k)

theorem double_fifth (b : ℕ) : (2*b)^5 = 32*b^5 := by
  ring

theorem next_small (t n : ℕ) (ht : t < n) : 32*t ≤ 32*(n+1) := by
  omega

theorem fifth_parameter (b h k : ℕ) (hb : b + 2 ≤ (h + 2)^k) :
    b^5 + 2 ≤ (h + 2)^(k*5) := by
  rw [Nat.pow_mul]
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left hb 5)
  have heq : (b + 2) ^ 5 = b ^ 5 + 2 + (10 * b ^ 4 + 40 * b ^ 3 + 80 * b ^ 2 + 80 * b + 30) := by ring
  rw [heq]
  exact Nat.le_add_right _ _

theorem squared_factor (a k u v : ℕ) (hu : u ≤ k * v) :
    2^(a * u^2) ≤ 2^((a*k^2) * v^2) := by
  apply Nat.pow_le_pow_right (by decide)
  have heq : (a * k ^ 2) * v ^ 2 = a * (k * v) ^ 2 := by ring
  rw [heq]
  exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left hu 2)

theorem boundary_budget {b h k : ℕ} (hb : b + 2 ≤ (h + 2)^k) (a c n : ℕ) :
    GI.LogSquaredBudget a c n (b^5) ≤ GI.LogSquaredBudget (a*(k*5)^2) c n h :=
  Nat.mul_le_mul_right _ (squared_factor a _ _ _
    (clog_power _ _ _ (fifth_parameter b h k hb)))

end GIE.Threshold
