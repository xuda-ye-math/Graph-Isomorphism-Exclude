module

public import GIModel.LogSquared
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Stability of the squared-log budget

The cost of a batch below pays for stand-alone witness calls. It excludes
construction of their input rows, inter-call bookkeeping and final assembly.
-/

namespace GI.LogSquaredBudget

theorem degree_shift (d : ℕ) : Nat.clog 2 (d + 3 + 2) ≤ Nat.clog 2 (d+2) + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h := Nat.le_pow_clog (b := 2) (by decide) (d+2)
  omega

theorem square_shift (d : ℕ) :
    (Nat.clog 2 (d + 3 + 2))^2 ≤ 9 * (Nat.clog 2 (d+2))^2 := by
  have h := degree_shift d
  have hp := Nat.clog_pos (b := 2) (n := d+2) (by decide) (by omega)
  calc
    _ ≤ (3 * Nat.clog 2 (d+2))^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by rw [mul_pow]; rfl

theorem internal {δ d : ℕ} (h : δ ≤ d) :
    (Nat.clog 2 (max 5 δ + 2))^2 ≤ 9 + (Nat.clog 2 (d+2))^2 := by
  rcases le_total δ 5 with hδ | hδ
  · rw [max_eq_left hδ]
    have hl : Nat.clog 2 (5+2) ≤ 3 := Nat.clog_le_of_le_pow (by decide)
    exact le_trans (Nat.pow_le_pow_left hl _) (Nat.le_add_right 9 _)
  · rw [max_eq_right hδ]
    exact le_trans (Nat.pow_le_pow_left (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)) _)
      (Nat.le_add_left _ _)

theorem order_shift (n b : ℕ) : (4*n+1+2)^b ≤ (n+2)^(3*b) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (n^3)]) _

theorem query (a b n d : ℕ) :
    LogSquaredBudget a b (4*n+1) (d+3) ≤ LogSquaredBudget (9*a) (3*b) n d := by
  apply Nat.mul_le_mul _ (order_shift n b)
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm 9, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (square_shift d)

theorem calls (n : ℕ) : 1 + 2*n*n ≤ (n+2)^3 := by
  nlinarith [Nat.zero_le (n^3)]

theorem batch (a b n d : ℕ) :
    (1 + 2*n*n) * LogSquaredBudget a b (4*n+1) (d+3) ≤
      LogSquaredBudget (9*a) (3*b+3) n d := by
  refine (Nat.mul_le_mul (calls n) (query a b n d)).trans ?_
  unfold LogSquaredBudget
  rw [pow_add, Nat.mul_comm ((n+2)^3), Nat.mul_assoc]

theorem single_batch (a b n d : ℕ) :
    (1 + 2*n*n) * (2^(a*(d+3)) * (4*n+1+2)^b) ≤
      2^(a*d) * (n+2)^(a*3+3*b+3) := by
  have ha : 2^(a*3) ≤ (n+2)^(a*3) := Nat.pow_le_pow_left (by omega) _
  rw [Nat.mul_add a d, pow_add]
  refine (Nat.mul_le_mul (calls n)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) (order_shift n b))).trans ?_
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

end GI.LogSquaredBudget
