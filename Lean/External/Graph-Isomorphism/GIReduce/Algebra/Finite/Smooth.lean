module

public import GIReduce.Algebra.Finite.Bezout
public import GIReduce.Algebra.Finite.Additive
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Small-prime bounds from a permutation cover

The factorial of the permutation degree annihilates the source group.
This avoids computing its order. Only primes up to the degree are tested.
The full factorization of an element order occurs solely in the proofs.
-/

namespace GI.FiniteAlgebra.Transport

def smallPrimes (s : ℕ) : List ℕ :=
  (List.range (s+1)).filter fun r => decide r.Prime

theorem mem_smallPrimes {r s : ℕ} : r ∈ smallPrimes s ↔ r.Prime ∧ r ≤ s := by
  simp [smallPrimes, and_comm]

theorem smallPrimes_nodup (s : ℕ) : (smallPrimes s).Nodup :=
  List.nodup_range.filter _

theorem smallPrimes_length (s : ℕ) : (smallPrimes s).length ≤ s + 1 := by
  simpa [smallPrimes] using List.length_filter_le (fun r => decide r.Prime) (List.range (s+1))

theorem factorial_bound (s : ℕ) : s.factorial ≤ 2 ^ (s * s) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem log_bound {m s : ℕ} (hd : m ∣ s.factorial) : Nat.log 2 m ≤ s * s := by
  have hn : 0 < m := Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos _)
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow hn.ne'
  exact lt_of_le_of_lt ((Nat.le_of_dvd (Nat.factorial_pos _) hd).trans (factorial_bound _))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

variable {G X H : Type*} [Group G] [Group H]

theorem pow_bound [Fintype X] (ρ : RightAction G X) (hρ : Function.Injective ρ.toPerm)
    (χ : G →* H) (g : G) :
    χ g ^ (Fintype.card X).factorial = 1 := by
  have h := orderOf_dvd_natCard (ρ.toPerm g)
  rw [Nat.card_perm, Nat.card_eq_fintype_card, orderOf_dvd_iff_pow_eq_one,
    ← map_pow, ← map_one ρ.toPerm] at h
  rw [← map_pow, hρ h, map_one]

variable {r N : ℕ}

theorem projected_order [Finite H] (hr : r.Prime) (hn : N ≠ 0) (x : H) (hx : x ^ N = 1) :
    orderOf (x ^ complementAt r N) = r ^ (orderOf x).factorization r := by
  apply Nat.dvd_antisymm
  · have h : orderOf (x ^ complementAt r N) ∣ r ^ exponentAt r N := by
      rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, complement_mul hr hn, hx]
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hr).mp h
    rw [hk, Nat.pow_dvd_pow_iff_le_right hr.one_lt,
      ← hr.pow_dvd_iff_le_factorization (orderOf_pos x).ne', ← hk]
    exact orderOf_pow_dvd _
  · apply ((complement_coprime hr hn).pow_left _).dvd_of_dvd_mul_left
    apply (Nat.ordProj_dvd _ _).trans
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]

variable [DecidableEq H]

/-- Number of base-`r` digits needed for the primary part of the order. -/
def height (r N : ℕ) (x : H) : ℕ :=
  Nat.findGreatest (fun k => k = 0 ∨ (x ^ complementAt r N) ^ (r ^ (k-1)) ≠ 1) (Nat.log 2 N)

theorem height_le (r N : ℕ) (x : H) : height r N x ≤ Nat.log 2 N :=
  Nat.findGreatest_le _

theorem height_eq [Finite H] (hr : r.Prime) (hn : N ≠ 0) (x : H) (hx : x ^ N = 1) :
    height r N x = (orderOf x).factorization r := by
  have hd := (Nat.ordProj_dvd _ r).trans (orderOf_dvd_iff_pow_eq_one.mpr hx)
  rw [height, Nat.findGreatest_eq_iff]
  refine ⟨Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hr.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)), ?_, ?_⟩
  · intro h
    right
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, projected_order hr hn x hx,
      Nat.pow_dvd_pow_iff_le_right hr.one_lt]
    omega
  · intro k hk _
    rw [Ne, ← orderOf_dvd_iff_pow_eq_one, projected_order hr hn x hx,
      Nat.pow_dvd_pow_iff_le_right hr.one_lt]
    omega

end GI.FiniteAlgebra.Transport
