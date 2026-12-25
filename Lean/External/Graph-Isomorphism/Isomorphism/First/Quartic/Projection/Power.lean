module

public import GIReduce.Bound.Small.Elementary

@[expose] public section

/-!
# A unary reserve for the exact factorial bound

The power of two used to test affordability is polynomial in the
requested enumeration limit. The lower estimate on a factorial uses
only the factors above its midpoint. No lower bound on either degree
or on the number of blocks is needed.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful

def exponent {d : ℕ} (t : TopQuestion d) :=
  t.J.degree * Nat.clog 2 (t.J.degree + 2) * t.q + t.q * Nat.clog 2 (t.q + 2)

theorem lower {d : ℕ} (t : TopQuestion d) : t.cardinalBound ≤ 2 ^ exponent t := by
  rw [exponent, Nat.pow_add, Nat.pow_mul 2 (_ * _)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Enumeration.factorial_le (le_refl _)) _)
    (Enumeration.factorial_le (le_refl _))

private theorem half (n : ℕ) : (n/2+1)^n ≤ n.factorial^2 := by
  have h : (n/2+1)^(n-n/2) ≤ n.factorial := by
    refine (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (n/2))).trans ?_
    exact Nat.factorial_mul_pow_le_factorial.trans (Nat.factorial_le (by omega))
  refine le_trans ?_ (Nat.pow_le_pow_left h _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem two_power (n : ℕ) : 2^n ≤ 2*n.factorial := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left 2 (Enumeration.factorial_ge n)

private theorem one_factor (n : ℕ) :
    2^(n * Nat.clog 2 (n+2)) ≤ 8*n.factorial^5 := by
  let m := Nat.clog 2 (n+2)
  have hp : 0 < m := Nat.clog_pos (by decide) (by omega)
  have ht : 2^(m-1) < n+2 := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show m-1 < m by omega)
  have hc : 2^m ≤ 8*(n/2+1) := by
    rw [show m = (m-1)+1 by omega, Nat.pow_succ]
    omega
  rw [Nat.mul_comm n, Nat.pow_mul]
  refine (Nat.pow_le_pow_left hc n).trans ?_
  rw [Nat.mul_pow, show 8 = 2^3 from rfl, ← Nat.pow_mul, Nat.mul_comm 3, Nat.pow_mul]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (two_power n) 3) (half n)).trans ?_
  rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_add]

theorem reserve {d : ℕ} (t : TopQuestion d) :
    2 ^ exponent t ≤ 64 * t.cardinalBound^8 := by
  let m := t.J.degree.factorial
  let n := t.q.factorial
  rw [exponent, Nat.pow_add, Nat.pow_mul 2 (_ * _)]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (one_factor _) _) (one_factor _)).trans ?_
  change (8 * m^5)^t.q * (8*n^5) ≤ 64 * (m ^ t.q * n)^8
  have q : 8^t.q ≤ (2*n)^3 := by
    rw [show 8 = 2^3 from rfl, ← Nat.pow_mul, Nat.mul_comm 3, Nat.pow_mul]
    exact Nat.pow_le_pow_left (two_power _) _
  have u : (m^5)^t.q ≤ (m^t.q)^8 := by
    rw [← Nat.pow_mul, Nat.mul_comm 5, Nat.pow_mul]
    exact Nat.pow_le_pow_right (Nat.pow_pos (Nat.factorial_pos _)) (by decide)
  rw [Nat.mul_pow 8]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul q u)).trans ?_
  exact le_of_eq (by ring)

theorem charge_limit {d : ℕ} (t : TopQuestion d) : t.cardinalBound ≤ t.exhaustiveCharge := by
  have h : t.cardinalBound ≤ Enumeration.scanCharge t.cardinalBound := by
    apply le_trans (Nat.le_succ _)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos
    ((by decide : 0 < 16).trans_le t.min_measure)))
  unfold Enumeration.charge
  omega

end GI.RAM.QuarticProjection
