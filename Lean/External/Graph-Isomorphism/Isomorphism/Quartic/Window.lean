module

public import GIModel.Quartic
public import Isomorphism.Window

@[expose] public section

/-!
# The fourth-root logarithmic degree range

The integer estimate holds at every order, including zero. The family
version uses a real fourth root and the same program throughout.
-/

namespace GI.Quartic

open Filter Asymptotics

theorem budget_window (C a b : ℕ) {n d K : ℕ}
    (hd : d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2))) :
    QuarticBudget C a b n d ≤ C * (n + 2) ^ (2 * (a * K) + b) := by
  have h : 2 ^ (1 + Nat.log 2 (n + 2)) ≤ (n + 2) ^ 2 := by
    rw [Nat.pow_add, Nat.pow_one, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (Nat.pow_log_le_self 2 (by omega))
  unfold QuarticBudget
  rw [Nat.pow_add, ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  calc
    _ ≤ 2 ^ (a * (K * (1 + Nat.log 2 (n + 2)))) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)
    _ = (2 ^ (1 + Nat.log 2 (n + 2))) ^ (a * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (a * K), Nat.pow_mul]
    _ ≤ ((n + 2) ^ 2) ^ (a * K) := Nat.pow_le_pow_left h _
    _ = _ := (Nat.pow_mul _ _ _).symm

/-- Turn a real fourth-root bound into one integer multiplier for the entire tail. -/
theorem eventually_degree (D : ℕ → ℕ)
    (h : (fun n => (D n : ℝ)) =O[atTop]
      (fun n => (Real.logb 2 (n + 2 : ℝ)) ^ (1 / 4 : ℝ))) :
    ∃ K : ℕ, ∀ᶠ n in atTop, D n ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) := by
  obtain ⟨k, hk⟩ := h.bound
  refine ⟨⌈k ^ 4⌉₊, ?_⟩
  filter_upwards [hk] with n hn
  obtain ⟨lo, hi⟩ := binary_log_bounds (n + 2)
  push_cast at lo hi
  have hlog : 0 ≤ Real.logb 2 (n + 2 : ℝ) := (Nat.cast_nonneg _).trans lo
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlog _)] at hn
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (D n)) hn 4
  rw [mul_pow, ← Real.rpow_mul_natCast hlog,
    show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  exact_mod_cast hpow.trans (mul_le_mul (Nat.le_ceil (k ^ 4)) hi.le hlog (Nat.cast_nonneg _))

variable {p : RAM.Program} {C a b : ℕ}
    (run : ∀ n d, OnOrder p n d (QuarticBudget C a b n d))

include run in
theorem polynomial (K n d : ℕ) (hd : d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2))) :
    OnOrder p n d (C * (n + 2) ^ (2 * (a * K) + b)) :=
  (run n d).mono (budget_window C a b hd)

include run in
theorem polynomial_family (D : ℕ → ℕ)
    (h : (fun n => (D n : ℝ)) =O[atTop]
      (fun n => (Real.logb 2 (n + 2 : ℝ)) ^ (1 / 4 : ℝ))) :
    ∃ e : ℕ, ∀ᶠ n in atTop, OnOrder p n (D n) (C * (n + 2) ^ e) := by
  obtain ⟨K, hK⟩ := eventually_degree D h
  exact ⟨2 * (a * K) + b, hK.mono fun n hn => polynomial run K n (D n) hn⟩

end GI.Quartic

namespace GI

open Filter Asymptotics

/-- A single program works on every instance and every degree family in the range. -/
def QuarticPolynomialWindow : Prop :=
  ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    (∀ n d, OnOrder p n d (QuarticBudget C a b n d)) ∧
    (∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
      OnOrder p n d (C * (n + 2) ^ (2 * (a * K) + b))) ∧
    ∀ D : ℕ → ℕ, (fun n => (D n : ℝ)) =O[atTop]
      (fun n => (Real.logb 2 (n + 2 : ℝ)) ^ (1 / 4 : ℝ)) →
      ∃ e : ℕ, ∀ᶠ n in atTop, OnOrder p n (D n) (C * (n + 2) ^ e)

theorem polynomial_window_of_uniform_quartic (h : UniformQuarticGI) :
    QuarticPolynomialWindow := by
  obtain ⟨p, C, a, b, hC, run⟩ := h
  have full (n d : ℕ) : OnOrder p n d (QuarticBudget C a b n d) := run n d
  exact ⟨p, C, a, b, hC, full, Quartic.polynomial full, Quartic.polynomial_family full⟩

end GI
