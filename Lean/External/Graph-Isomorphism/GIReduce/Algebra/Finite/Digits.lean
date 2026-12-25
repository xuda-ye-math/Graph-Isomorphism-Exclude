module

public import GITheory.Algebra.Finite.Primary

@[expose] public section

/-!
# Recovering an exponent by prime digits

Each recursion step searches exactly the range `0, …, r−1`. It cancels
that digit and continues with the base raised to `r`. Correctness does
not require a discrete-logarithm oracle.
-/

namespace GI.FiniteAlgebra

variable {G : Type*} [Group G] [DecidableEq G]

def digit (r k : ℕ) (g x : G) : ℕ :=
  ((List.range r).find? fun j => decide ((g ^ (r ^ k)) ^ j = x ^ (r ^ k))).getD 0

def digitLog (r : ℕ) : ℕ → G → G → ℕ
  | 0, _, _ => 0
  | k+1, g, x =>
    let j := digit r k g x
    j + r * digitLog r k (g ^ r) (x / g ^ j)

theorem digit_pow {r k : ℕ} (hr : 0 < r) {g : G} (hg : orderOf g = r ^ (k+1)) (n : ℕ) :
    digit r k g (g ^ n) = n % r := by
  have ho : orderOf (g ^ r ^ k) = r := by
    rw [orderOf_pow_of_dvd (pow_pos hr k).ne' (by rw [hg, pow_succ]; exact dvd_mul_right _ _),
      hg, pow_succ', Nat.mul_div_cancel _ (pow_pos hr _)]
  let test := fun j : ℕ => decide ((g ^ (r ^ k)) ^ j = (g ^ n) ^ (r ^ k))
  have iff (j : ℕ) : test j = true ↔ j % r = n % r := by
    dsimp only [test]
    rw [decide_eq_true_eq, pow_right_comm g n, pow_inj_mod, ho]
  unfold digit
  cases h : (List.range r).find? test with
  | none =>
    exact (List.find?_eq_none.mp h (n % r) (List.mem_range.mpr (Nat.mod_lt _ hr))
      ((iff _).mpr (Nat.mod_mod _ _))).elim
  | some j =>
    have hj := (iff _).mp (List.find?_some h)
    rwa [Nat.mod_eq_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))] at hj

theorem digitLog_pow {r : ℕ} (hr : 0 < r) (k : ℕ) (g : G) (hg : orderOf g = r ^ k)
    (n : ℕ) (hn : n < r ^ k) : digitLog r k g (g ^ n) = n := by
  induction k generalizing g n with
  | zero =>
    rw [pow_zero] at hn
    rw [digitLog]
    omega
  | succ k ih =>
    have h' : orderOf (g ^ r) = r ^ k := by
      rw [orderOf_pow_of_dvd hr.ne' (by rw [hg, pow_succ]; exact dvd_mul_left _ _),
        hg, pow_succ, Nat.mul_div_cancel _ hr]
    have hn' : n / r < r ^ k := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [← pow_succ])
    have he : g ^ n / g ^ (n % r) = (g ^ r) ^ (n / r) := by
      rw [← pow_mul, div_eq_iff_eq_mul, ← pow_add, Nat.div_add_mod]
    simp only [digitLog, digit_pow hr hg]
    rw [he, ih _ h' _ hn', Nat.mod_add_div]

theorem digitLog_correct [Finite G] [IsCyclic G] {r : ℕ} (hr : 0 < r) (k : ℕ)
    (g x : G) (hg : orderOf g = r ^ k) (hx : x ^ (r ^ k) = 1) :
    digitLog r k g x < r ^ k ∧ g ^ digitLog r k g x = x := by
  obtain ⟨n, hn, rfl⟩ := power_of_order_dvd
    (show orderOf x ∣ orderOf g by rw [hg, orderOf_dvd_iff_pow_eq_one]; exact hx)
  rw [hg] at hn
  rw [digitLog_pow hr k g hg n hn]
  exact ⟨hn, rfl⟩

end GI.FiniteAlgebra
