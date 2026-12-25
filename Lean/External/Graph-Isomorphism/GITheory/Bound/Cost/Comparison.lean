module

public import GITheory.Bound.Cost.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Real interpretation of the integer graph budget

The comparison is valid at every degree, including zero. For positive graph
order the shift by two is absorbed into a constant depending only on the
polynomial exponent.
-/

namespace GI

noncomputable def loglogDegree (d : ℕ) : ℝ := Real.logb 2 (Real.logb 2 (d + 4 : ℝ))

theorem binary_log_bounds (n : ℕ) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n ∧ Real.logb 2 n < ((1 + Nat.log 2 n : ℕ) : ℝ) := by
  constructor
  · simpa using Real.natLog_le_logb n 2
  · have h := Nat.lt_floor_add_one (Real.logb (↑(2 : ℕ)) n)
    rw [Real.natFloor_logb_natCast] at h
    simpa [add_comm] using h

theorem degree_log_ge_two (d : ℕ) : 2 ≤ Real.logb 2 (d + 4 : ℝ) := by
  have h : 2 ≤ Nat.log 2 (d + 4) :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  have hc := le_trans (Nat.cast_le (α := ℝ) |>.mpr h) (binary_log_bounds _).1
  simpa using hc

theorem loglogDegree_ge_one (d : ℕ) : 1 ≤ loglogDegree d := by
  have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num)
    (degree_log_ge_two d)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- `loglogUp` is an upper approximation within an absolute factor of three. -/
theorem loglogUp_comparison (d : ℕ) :
    loglogDegree d ≤ (loglogUp d : ℝ) ∧ (loglogUp d : ℝ) ≤ 3 * loglogDegree d := by
  let n := 1 + Nat.log 2 (d + 4)
  let x := Real.logb 2 (d + 4 : ℝ)
  have hx : 2 ≤ x := degree_log_ge_two d
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hin : x ≤ (n : ℝ) := by
    simpa [x, n] using (binary_log_bounds (d + 4)).2.le
  have hout : (n : ℝ) ≤ 2 * x := by
    have he : (Nat.log 2 (d + 4) : ℝ) ≤ x := by
      simpa [x] using (binary_log_bounds (d + 4)).1
    unfold n
    push_cast
    linarith
  change Real.logb 2 x ≤ ((1 + Nat.log 2 n : ℕ) : ℝ) ∧
    ((1 + Nat.log 2 n : ℕ) : ℝ) ≤ 3 * Real.logb 2 x
  constructor
  · exact le_trans (Real.logb_le_logb_of_le h₂ (by linarith) hin) (binary_log_bounds n).2.le
  · have hl := Real.logb_le_logb_of_le h₂ (show (0 : ℝ) < n by linarith) hout
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one h₂] at hl
    have hx' : 1 ≤ Real.logb 2 x := loglogDegree_ge_one d
    push_cast
    linarith only [hl, (binary_log_bounds n).1, hx']

theorem budget_real_bound (C a b n d : ℕ) (hn : 1 ≤ n) :
    (Budget C a b n d : ℝ) ≤
      (C : ℝ) * 3 ^ b * (2 : ℝ) ^ (3 * (a : ℝ) * d * loglogDegree d) * (n : ℝ) ^ b := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (2 : ℝ) ^ (a * d * loglogUp d) ≤
      (2 : ℝ) ^ (3 * (a : ℝ) * d * loglogDegree d) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    calc
      _ ≤ (a : ℝ) * d * (3 * loglogDegree d) :=
        mul_le_mul_of_nonneg_left (loglogUp_comparison d).2 (by positivity)
      _ = _ := by ring
  have hp : (n + 2 : ℝ) ^ b ≤ (3 * n : ℝ) ^ b :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold Budget
  push_cast
  calc
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (3 * (a : ℝ) * d * loglogDegree d) * (3 * n : ℝ) ^ b :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hp (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The polynomial-window implication, with all constants explicit. -/
theorem budget_window {n d K : ℕ} (C a b : ℕ) (hn : 1 ≤ n)
    (h : (d : ℝ) * loglogDegree d ≤ (K : ℝ) * Real.logb 2 n) :
    Budget C a b n d ≤ C * 3 ^ b * n ^ (3 * a * K + b) := by
  have he : (2 : ℝ) ^ (3 * (a : ℝ) * d * loglogDegree d) ≤
      (n : ℝ) ^ (3 * a * K) := by
    apply (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num) (by positivity) (by positivity)).mp
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]
    push_cast
    rw [mul_assoc _ (d : ℝ), mul_assoc _ (K : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hc : (Budget C a b n d : ℝ) ≤ (C : ℝ) * 3 ^ b * (n : ℝ) ^ (3 * a * K + b) := by
    apply le_trans (budget_real_bound C a b n d hn)
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
  exact_mod_cast hc

end GI
