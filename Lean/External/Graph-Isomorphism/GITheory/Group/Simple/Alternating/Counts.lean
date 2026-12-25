module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Comparing centralizer orders for elements of order three

For two disjoint three-cycles the extra unused letter in degree at
least seven breaks the exceptional equality in degree six. For at
least three cycles the factorial of the used letters alone suffices.
-/

namespace GI.Alternating

def centralSize (n k : ℕ) : ℕ :=
  (n - k * 3).factorial * 3 ^ k * k.factorial

theorem centralSize_one (n : ℕ) : centralSize n 1 = (n - 3).factorial * 3 := by
  simp [centralSize]

theorem triple_factorial (n : ℕ) :
    (n + 3).factorial = ((n + 3) * (n + 2) * (n + 1)) * n.factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  simp only [mul_assoc]

theorem centralSize_two {n : ℕ} (hn : 7 ≤ n) : centralSize n 2 < centralSize n 1 := by
  let m := n - 6
  have hm : 1 ≤ m := by unfold m; omega
  have h : 6 < (m + 3) * (m + 2) * (m + 1) := by
    apply lt_of_lt_of_le (show 6 < 4 * 3 * 2 by decide)
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rw [centralSize_one, show n - 3 = m + 3 by unfold m; omega, triple_factorial]
  change m.factorial * 9 * 2 < _
  rw [show m.factorial * 9 * 2 = 6 * m.factorial * 3 by
    rw [mul_assoc, show 9 * 2 = 6 * 3 by decide, ← mul_assoc, mul_comm m.factorial]]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos _)) (by decide)

theorem factorial_gap {k : ℕ} (hk : 3 ≤ k) :
    3 ^ k * k.factorial < (k * 3 - 3).factorial * 3 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    let m := k * 3 - 3
    have h : 3 * (k + 1) ≤ (m + 3) * (m + 2) * (m + 1) := by
      unfold m
      apply le_trans (show 3 * (k + 1) ≤ (k * 3 - 3 + 3) * 2 * 1 by omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    rw [pow_succ', Nat.factorial_succ, mul_mul_mul_comm,
      show (k + 1) * 3 - 3 = m + 3 by unfold m; omega, triple_factorial, mul_assoc _ m.factorial]
    exact (Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < 3 * (k + 1))).trans_le
      (Nat.mul_le_mul_right _ h)

theorem centralSize_lt {n k : ℕ} (hn : 7 ≤ n) (hk : 2 ≤ k) (hkn : k * 3 ≤ n) :
    centralSize n k < centralSize n 1 := by
  rcases hk.eq_or_lt with rfl | hk
  · exact centralSize_two hn
  rw [centralSize_one, centralSize, mul_assoc]
  have h := Nat.mul_lt_mul_of_pos_left (factorial_gap hk) (Nat.factorial_pos (n - k * 3))
  rw [← mul_assoc _ (k * 3 - 3).factorial 3] at h
  apply h.trans_le
  apply Nat.mul_le_mul_right
  have hsum : n - 3 = (n - k * 3) + (k * 3 - 3) := by omega
  rw [hsum]
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

end GI.Alternating
