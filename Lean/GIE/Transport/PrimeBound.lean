module

public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-! # A polynomial search range for a characteristic avoiding a given integer -/

namespace GIE.Transport

open Finset

def sieve (s : ℕ) := 4*(s+3)^2

theorem sieve_lt (s : ℕ) : (2*(s+4))*(s+1) < sieve s := by
  unfold sieve
  nlinarith

theorem sieve_width (s : ℕ) : sieve s + 1 ≤ 2^(2*(s+4)) := by
  have h : s + 3 < 2 ^ (s + 3) := Nat.lt_two_pow_self
  have h₁ : 2 * (s + 4) ≤ 2 ^ (s + 4) := by
    rw [Nat.pow_succ 2 (s + 3)]
    omega
  calc
    _ ≤ (2 * (s + 4)) ^ 2 := by unfold sieve; nlinarith
    _ ≤ (2 ^ (s + 4)) ^ 2 := Nat.pow_le_pow_left h₁ 2
    _ = 2 ^ (2 * (s + 4)) := by rw [← pow_mul, Nat.mul_comm (s+4)]

theorem factorial_bits (m : ℕ) : m.factorial ≤ 2^(m^2) := by
  rw [pow_two m, Nat.pow_mul]
  exact (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le m)

theorem det_bits (k m : ℕ) (h : k ≤ m) :
    k.factorial * m^k ≤ 2^(2*m^2) := by
  rw [two_mul, pow_add]
  have hu : m^k ≤ 2^(m^2) := by
    rw [pow_two m, Nat.pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h)
  exact Nat.mul_le_mul ((Nat.factorial_le h).trans (factorial_bits m)) hu

theorem primes_many (s : ℕ) : s < (sieve s).primesLE.card := by
  let n := sieve s
  have hn : n ≠ 0 := by unfold n sieve; positivity
  have h : n.lcmUpto ≤ n^n.primesLE.card := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc
      _ ≤ ∏ _p ∈ n.primesLE, n := Finset.prod_le_prod fun p _ => Nat.pow_log_le_self p hn
      _ = _ := prod_const _
  by_contra! hs
  have h' : 2^n ≤ 2^((2*(s+4))*(s+1)) := by
    calc
      _ ≤ (n+1)*n.lcmUpto := Chebyshev.two_pow_le_mul_lcmUpto _
      _ ≤ 2^(2*(s+4)) * (2^(2*(s+4)))^s := Nat.mul_le_mul (sieve_width s)
        (h.trans ((Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hs).trans
          (Nat.pow_le_pow_left ((Nat.le_succ n).trans (sieve_width s)) _)))
      _ = _ := by rw [Nat.pow_mul 2 (2*(s+4)) (s+1)]; exact Nat.pow_succ'.symm
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (sieve_lt s)).not_ge h'

theorem few_factors {D s : ℕ} (h : 0 < D) (hb : D ≤ 2^s) :
    D.primeFactors.card ≤ s := by
  have he : 2^D.primeFactors.card ≤ D := by
    calc
      _ = ∏ _p ∈ D.primeFactors, 2 := (prod_const ..).symm
      _ ≤ ∏ p ∈ D.primeFactors, p := Finset.prod_le_prod
        fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ D := Nat.le_of_dvd h (Nat.prod_primeFactors_dvd D)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he.trans hb)

theorem prime_avoiding {D s : ℕ} (h : 0 < D) (hb : D ≤ 2^s) :
    ∃ p ≤ sieve s, Nat.Prime p ∧ ¬p ∣ D := by
  by_contra! bad
  have e : (sieve s).primesLE ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,bad p le pr,h.ne'⟩
  exact (primes_many s).not_ge ((card_le_card e).trans (few_factors h hb))

theorem large_prime {D s : ℕ} (m : ℕ) (h : 0 < D) (hb : D ≤ 2^s) :
    ∃ p ≤ sieve (m^2+s), Nat.Prime p ∧ m < p ∧ ¬p ∣ D := by
  have hb' : m.factorial * D ≤ 2^(m^2+s) := by
    rw [pow_add]
    exact Nat.mul_le_mul (factorial_bits m) hb
  obtain ⟨p,le,pr,good⟩ := prime_avoiding (Nat.mul_pos (Nat.factorial_pos m) h) hb'
  exact ⟨p,le,pr,lt_of_not_ge (fun l => good (dvd_mul_of_dvd_left
    (Nat.dvd_factorial pr.pos l) D)),fun hd => good (dvd_mul_of_dvd_right hd _)⟩

end GIE.Transport
