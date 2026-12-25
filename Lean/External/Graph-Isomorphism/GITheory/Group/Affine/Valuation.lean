module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-!
# Bounding prime valuations of a geometric progression

The bound uses a square of the starting value to treat the prime two
together with the odd primes. For all exponents n the extra cost is
at most the valuation of n, which will sum to a factorial valuation.
-/

namespace GI.Affine

variable {ℓ x n : ℕ}

theorem emul_factor (hℓ : ℓ.Prime) (hx : 0 < x) :
    emultiplicity ℓ x = (x.factorization ℓ : ℕ∞) := by
  rw [(Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one,hx⟩).emultiplicity_eq_multiplicity,
    Nat.multiplicity_eq_factorization hℓ]

theorem positive_difference (hx : 1 < x) (hn : 0 < n) : 0 < x^n - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' hx)

theorem valuation_mono {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    a.factorization ℓ ≤ b.factorization ℓ :=
  (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos h hb).ne' hb.ne').mpr h ℓ

theorem two_valuation (hx : 1 < x) (hn : 0 < n) (hd : 2 ∣ x-1) (hnd : ¬2 ∣ x) :
    (x^n - 1).factorization 2 ≤ (x^2 - 1).factorization 2 + n.factorization 2 := by
  have hpos := Nat.mul_pos (by decide : 0 < 2) hn
  have hl := Nat.two_pow_sub_pow hd hnd (n := 2*n) (even_two_mul n)
  rw [one_pow,emul_factor Nat.prime_two (positive_difference hx hpos),
    emul_factor Nat.prime_two (Nat.succ_pos _),
    emul_factor Nat.prime_two (by omega : 0 < x - 1),emul_factor Nat.prime_two hpos] at hl
  have hv : (x^(2*n) - 1).factorization 2 + 1 =
      (x+1).factorization 2 + (x-1).factorization 2 + (2*n).factorization 2 := by
    exact_mod_cast hl
  have he : x^2 - 1 = (x+1)*(x-1) := by
    rw [Nat.mul_sub, Nat.mul_one,pow_two, Nat.add_mul, Nat.one_mul]
    omega
  rw [he,Nat.factorization_mul (Nat.succ_ne_zero _) (by omega),Finsupp.add_apply,Nat.succ_eq_add_one]
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.ne',Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  apply (valuation_mono (positive_difference hx hpos)
    (Nat.pow_sub_one_dvd_pow_sub_one x (dvd_mul_left n 2))).trans
  omega

theorem geometric_valuation (hℓ : ℓ.Prime) (hx : 1 < x) (hn : 0 < n)
    (hd : ℓ ∣ x-1) (hnd : ¬ ℓ ∣ x) :
    (x^n - 1).factorization ℓ ≤ (x^2 - 1).factorization ℓ + n.factorization ℓ := by
  by_cases he : ℓ = 2
  · subst ℓ
    exact two_valuation hx hn hd hnd
  have hl := Nat.emultiplicity_pow_sub_pow hℓ (hℓ.odd_of_ne_two he) hd hnd n
  rw [one_pow,emul_factor hℓ (positive_difference hx hn),emul_factor hℓ
    (by omega : 0 < x - 1),emul_factor hℓ hn] at hl
  have hv : (x^n - 1).factorization ℓ = (x-1).factorization ℓ + n.factorization ℓ := by
    exact_mod_cast hl
  rw [hv]
  apply Nat.add_le_add_right
  exact valuation_mono (positive_difference hx (by decide : 0 < 2))
    (by simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one x (one_dvd 2))

end GI.Affine
