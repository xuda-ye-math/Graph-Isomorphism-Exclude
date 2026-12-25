module

public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Order bounds for narrow fibers and transported labels
-/

namespace GI.Auxiliary.SingleExponential.Forest

theorem small_factorial (n d : ℕ) (h : n ≤ 2 ^ d) :
    n.factorial ≤ 2 ^ (d * n) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.factorial_le_pow n) (Nat.pow_le_pow_left h n)

theorem power_bound (q p d n : ℕ) (h : q ≤ 2 ^ (d * n)) (hn : 2 ≤ n) :
    q ^ p ≤ 2 ^ (2 * d * (p * (n - 1))) := by
  have h1 : n ≤ 2 * (n - 1) := by omega
  have h2 : d * n * p ≤ 2 * d * (p * (n - 1)) := by
    calc
      d * n * p = d * p * n := by ac_rfl
      _ ≤ d * p * (2 * (n - 1)) := Nat.mul_le_mul_left (d * p) h1
      _ = 2 * d * (p * (n - 1)) := by ac_rfl
  calc
    q ^ p ≤ (2 ^ (d * n)) ^ p := Nat.pow_le_pow_left h p
    _ = 2 ^ (d * n * p) := (Nat.pow_mul 2 (d * n) p).symm
    _ ≤ 2 ^ (2 * d * (p * (n - 1))) := Nat.pow_le_pow_right (by omega) h2

theorem narrow_factorial (n m : ℕ) (h : n ^ 2 ≤ m) : n.factorial ≤ 2 ^ m := by
  calc
    n.factorial ≤ 2 ^ (n * n) := small_factorial n n (Nat.le_of_lt Nat.lt_two_pow_self)
    _ = 2 ^ (n ^ 2) := by rw [Nat.pow_two]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h

theorem compare_factorial (n m : ℕ) (h : n < m) (hm : 3 ≤ m) :
    2 * n.factorial < m.factorial := by
  obtain _ | m := m
  · omega
  rw [Nat.factorial_succ]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (Nat.factorial_pos n))
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_of_lt_succ h)))

theorem sep_square (n m : ℕ) (h : n ^ 2 < m) (hm : 4 ≤ m) :
    n + 2 ≤ m := by
  cases Nat.lt_or_ge n 2 with
  | inl hn => omega
  | inr hn =>
    have h1 : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn
    rw [Nat.pow_two] at h
    omega

end GI.Auxiliary.SingleExponential.Forest
