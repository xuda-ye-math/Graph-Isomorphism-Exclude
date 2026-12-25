module

public import GITheory.Bound.Cost.Comparison

@[expose] public section

/-!
# Polynomial and logarithmic degree windows

All asymptotic conclusions here are for the public numeric budget.
Instantiating them for a graph program requires its separate run bound.
-/

namespace GI

open Filter Asymptotics

noncomputable def tripleLog (n : ℕ) : ℝ := Real.logb 2 (Real.logb 2 (Real.logb 2 n))

namespace Window

variable {n d K : ℕ}

theorem log_ge_four (hn : 16 ≤ n) : 4 ≤ Real.logb 2 n := by
  have h : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  exact le_trans (by exact_mod_cast h) (binary_log_bounds _).1

theorem loglog_ge_two (hn : 16 ≤ n) : 2 ≤ Real.logb 2 (Real.logb 2 n) := by
  have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num)
    (log_ge_four hn)
  have he : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rwa [he] at h

theorem triple_ge_one (hn : 16 ≤ n) : 1 ≤ tripleLog n := by
  have h := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by norm_num)
    (loglog_ge_two hn)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

theorem log_succ_le (K : ℕ) : Real.logb 2 (K + 1 : ℝ) ≤ K := by
  apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
  rw [Real.rpow_natCast]
  exact_mod_cast Binary.succ_le_pow K

/-- A logarithmic degree bound suffices to control its double logarithm.
The constants are uniform already for `n ≥ 16`. -/
theorem degree_loglog (hn : 16 ≤ n) (hd : (d : ℝ) ≤ (K : ℝ) * Real.logb 2 n) :
    loglogDegree d ≤ (K + 1 : ℝ) * tripleLog n := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hl := log_ge_four hn
  have hll := loglog_ge_two hn
  have h₁ : Real.logb 2 (d + 4 : ℝ) ≤ (K + 1 : ℝ) * Real.logb 2 (Real.logb 2 n) := by
    have hmul : (d + 4 : ℝ) ≤ (K + 1 : ℝ) * Real.logb 2 n := by linarith
    have he := Real.logb_le_logb_of_le hb (by positivity) hmul
    rw [Real.logb_mul (by positivity) (by linarith)] at he
    have hK := mul_le_mul_of_nonneg_left (show 1 ≤ Real.logb 2 (Real.logb 2 n) by linarith)
      (Nat.cast_nonneg (α := ℝ) K)
    linarith only [he, hK, log_succ_le K]
  have h₂ := Real.logb_le_logb_of_le hb (by linarith [degree_log_ge_two d]) h₁
  rw [Real.logb_mul (by positivity) (by linarith)] at h₂
  have hK := mul_le_mul_of_nonneg_left (triple_ge_one hn) (Nat.cast_nonneg (α := ℝ) K)
  unfold loglogDegree tripleLog at *
  linarith only [h₂, hK, log_succ_le K]

/-- The range `d ≤ K log n / log log log n` lies inside the polynomial window. -/
theorem divided_log (hn : 16 ≤ n)
    (hd : (d : ℝ) ≤ (K : ℝ) * (Real.logb 2 n / tripleLog n)) :
    (d : ℝ) * loglogDegree d ≤ ((K * (K + 1) : ℕ) : ℝ) * Real.logb 2 n := by
  have ht := triple_ge_one hn
  have hl : 0 ≤ Real.logb 2 n := by linarith [log_ge_four hn]
  have hd' := le_trans hd
    (mul_le_mul_of_nonneg_left (div_le_self hl ht) (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_left (degree_loglog hn hd') (Nat.cast_nonneg (α := ℝ) d)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < tripleLog n)] at hd
  push_cast
  calc
    _ ≤ _ := he
    _ = (d : ℝ) * tripleLog n * (K + 1 : ℝ) := by ring
    _ ≤ (K : ℝ) * Real.logb 2 n * (K + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

/-- At logarithmic degree the remaining exponent is linear in the triple log. -/
theorem log_degree_budget (C a b : ℕ) (hn : 16 ≤ n)
    (hd : (d : ℝ) ≤ (K : ℝ) * Real.logb 2 n) :
    (Budget C a b n d : ℝ) ≤ (C : ℝ) * 3 ^ b *
      (n : ℝ) ^ (((3 * a * K * (K + 1) + b : ℕ) : ℝ) * tripleLog n) := by
  have hn' : 1 ≤ n := by omega
  have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  have hl : 0 ≤ Real.logb 2 n := by linarith [log_ge_four hn]
  have ht := triple_ge_one hn
  have he := mul_le_mul hd (degree_loglog hn hd)
    (show 0 ≤ loglogDegree d by linarith [loglogDegree_ge_one d]) (by positivity)
  apply le_trans (budget_real_bound C a b n d hn')
  rw [mul_assoc ((C : ℝ) * 3 ^ b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  push_cast
  have hdg := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 3 * a by positivity)
  have hb := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ b * Real.logb 2 n by positivity)
  linarith only [hdg, hb]

private theorem nat_parameter {f g : ℕ → ℝ} (h : f =O[atTop] g)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n) :
    ∃ K : ℕ, ∀ᶠ n in atTop, f n ≤ (K : ℝ) * g n := by
  obtain ⟨k, hk⟩ := h.bound
  refine ⟨⌈k⌉₊, ?_⟩
  filter_upwards [hk, hf, hg] with n h₁ h₂ h₃
  rw [Real.norm_of_nonneg h₂, Real.norm_of_nonneg h₃] at h₁
  exact le_trans h₁ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) h₃)

/-- Family form of the general polynomial window. -/
theorem polynomial (C a b : ℕ) (D : ℕ → ℕ)
    (h : (fun n => (D n : ℝ) * loglogDegree (D n)) =O[atTop] (fun n => Real.logb 2 n)) :
    ∃ E : ℕ, ∀ᶠ n in atTop, Budget C a b n (D n) ≤ C * 3 ^ b * n ^ E := by
  obtain ⟨K, hk⟩ := nat_parameter h
    (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _)
      (le_trans zero_le_one (loglogDegree_ge_one _)))
    ((eventually_ge_atTop 16).mono fun _ hn => le_trans (by norm_num) (log_ge_four hn))
  refine ⟨3 * a * K + b, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 1] with n h₁ hn
  exact budget_window C a b hn h₁

/-- In particular, degrees of order at most log n divided by the triple log. -/
theorem polynomial_divided_log (C a b : ℕ) (D : ℕ → ℕ)
    (h : (fun n => (D n : ℝ)) =O[atTop] (fun n => Real.logb 2 n / tripleLog n)) :
    ∃ E : ℕ, ∀ᶠ n in atTop, Budget C a b n (D n) ≤ C * 3 ^ b * n ^ E := by
  obtain ⟨K, hk⟩ := nat_parameter h (Eventually.of_forall fun n => Nat.cast_nonneg _)
    ((eventually_ge_atTop 16).mono fun _ hn =>
      div_nonneg (le_trans (by norm_num) (log_ge_four hn))
        (le_trans zero_le_one (triple_ge_one hn)))
  refine ⟨3 * a * (K * (K + 1)) + b, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 16] with n h₁ hn
  exact budget_window C a b (by omega) (divided_log hn h₁)

/-- The upper bound in the logarithmic range also covers `Θ(log n)`. -/
theorem logarithmic (C a b : ℕ) (D : ℕ → ℕ)
    (h : (fun n => (D n : ℝ)) =O[atTop] (fun n => Real.logb 2 n)) :
    ∃ E : ℕ, ∀ᶠ n in atTop, (Budget C a b n (D n) : ℝ) ≤
      (C : ℝ) * 3 ^ b * (n : ℝ) ^ ((E : ℝ) * tripleLog n) := by
  obtain ⟨K, hk⟩ := nat_parameter h (Eventually.of_forall fun n => Nat.cast_nonneg _)
    ((eventually_ge_atTop 16).mono fun _ hn => le_trans (by norm_num) (log_ge_four hn))
  refine ⟨3 * a * K * (K + 1) + b, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 16] with n h₁ hn
  exact log_degree_budget C a b hn h₁

end Window

end GI
