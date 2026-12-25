module

public import GIReduce.Algebra.Finite.Cost.Preimage.Program

@[expose] public section

/-!
# Binary powering and a bound for all small-prime exponents

Use a uniform binary length bound for the factorial, its divisors,
and powers of a prime at most s with exponent at most s². To apply a
signed Bézout coefficient to a source element, first reduce it modulo
the factorial. This avoids a group-operation cost assumption on the
particular integer representatives selected by the Euclidean algorithm.
-/

namespace GI.FiniteAlgebra.ScalarProgram

open Transport

variable {G H X : Type*}

def power [One X] (mul : X → X → Plan G H X) (x : X) (n : ℕ) : Plan G H X :=
  if h : n = 0 then .done 1
  else
    (power mul x (n/2)).bind fun y =>
    (mul y y).bind fun z =>
      if n%2 = 0 then .done z else mul z x
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

variable [Group G] [Group H] [DecidableEq H]

theorem power_bound [Monoid X] (mul : X → X → Plan G H X)
    (hm : ∀ x y, Computes (mul x y) (x*y) 1) (x : X) {n w : ℕ} (hn : n < 2^w) :
    Computes (power mul x n) (x^n) (2*w) := by
  induction w generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn),power,dite_eq_left rfl,pow_zero,Nat.mul_zero]
    exact Computes.done _
  | succ w ih =>
    rw [power]
    split
    next hz =>
      rw [hz,pow_zero]
      exact (Computes.done _).relax (Nat.zero_le _)
    next hz =>
      rw [pow_succ] at hn
      rw [Nat.mul_succ]
      refine (ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hn)).bind ?_
      refine (hm _ _).bind (b := 1) ?_
      split
      next he =>
        have eq : n/2+n/2 = n := by omega
        rw [← pow_add,eq]
        exact (Computes.done _).relax (Nat.zero_le _)
      next he =>
        have eq : n/2+n/2+1 = n := by omega
        exact (hm _ _).replace (by rw [← pow_add,← pow_succ,eq])

def bits (s : ℕ) := s + s*s + s*(s*s) + 1
def powUnits (s : ℕ) := 2*bits s

theorem small {s a : ℕ} (ha : a ≤ s) : a < 2^bits s :=
  (ha.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))

theorem divisor {s a : ℕ} (ha : a ≤ s.factorial) : a < 2^bits s :=
  (ha.trans (factorial_bound _)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold bits; omega))

theorem primary {s r k : ℕ} (hr : r ≤ s) (hk : k ≤ s*s) : r^k < 2^bits s := by
  apply (Nat.pow_le_pow_left (hr.trans Nat.lt_two_pow_self.le) k).trans_lt
  rw [← pow_mul]
  have := Nat.mul_le_mul_left s hk
  exact Nat.pow_lt_pow_right (by decide) (by unfold bits; omega)

def spow := power (sourceMul (G := G) (H := H))
def tpow := power (targetMul (G := G) (H := H))

theorem source_power (x : G) {n s : ℕ} (hn : n < 2^bits s) :
    Computes (H := H) (spow x n) (x^n) (powUnits s) :=
  power_bound _ Computes.source _ hn

theorem target_power (x : H) {n s : ℕ} (hn : n < 2^bits s) :
    Computes (G := G) (tpow x n) (x^n) (powUnits s) :=
  power_bound _ Computes.target _ hn

def signed (s : ℕ) (x : G) (m : ℤ) : Plan G H G :=
  spow x (m % (s.factorial : ℤ)).toNat

theorem signed_power (s : ℕ) (x : G) (m : ℤ) (hx : x ^ s.factorial = 1) :
    Computes (H := H) (signed s x m) (x^m) (powUnits s) := by
  have hp : (0 : ℤ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have he := Int.emod_nonneg m hp.ne'
  have ht := Int.emod_lt_of_pos m hp
  have hl : (m % (s.factorial : ℤ)).toNat ≤ s.factorial := by omega
  exact (source_power x (divisor hl)).replace (by
    rw [← zpow_natCast,Int.toNat_of_nonneg he]
    exact (zpow_eq_zpow_emod' m hx).symm)

end GI.FiniteAlgebra.ScalarProgram
