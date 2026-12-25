module

public import GITheory.Bound.LogSquared.Scale
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# The size restriction for a direct string call

The domain is polynomial in (d+2)(1+clog₂(N+2)). Squaring a domain only
doubles its fixed exponent. A quasipolynomial bound on the domain alone
would lose a second factor of the squared logarithm.
-/

namespace GI.LogSquaredBudget

def domain (d N : ℕ) := (d+2) * (Nat.clog 2 (N+2) + 1)

theorem domain_two (d N : ℕ) : 2 ≤ domain d N :=
  le_trans (show 2 ≤ d+2 by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem square_domain {t d N k : ℕ} (h : t ≤ domain d N ^ k) :
    t * t ≤ domain d N ^ (k*2) := by
  rw [pow_mul,sq]
  exact Nat.mul_le_mul h h

theorem log_domain {t d N k : ℕ} (h : t ≤ domain d N ^ k) :
    Nat.clog 2 (t+2) ≤
      (Nat.clog 2 (d+2) + Nat.clog 2 (Nat.clog 2 (N+2) + 1)) * (k+2) := by
  have hd := domain_two d N
  have h₁ : 1 ≤ domain d N ^ k := Nat.one_le_pow _ _ (by omega)
  have h₂ : t+2 ≤ domain d N ^ (k+2) := by
    rw [pow_add]
    have hs := Nat.pow_le_pow_left hd 2
    exact le_trans (show t+2 ≤ domain d N ^ k * 2^2 by omega) (Nat.mul_le_mul_left _ hs)
  apply Nat.clog_le_of_le_pow
  rw [pow_mul,pow_add 2]
  exact h₂.trans (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.le_pow_clog (b := 2) (by decide) (d+2))
    (Nat.le_pow_clog (b := 2) (by decide) (Nat.clog 2 (N+2)+1))) _)

theorem loglog_square (N : ℕ) :
    Nat.clog 2 (Nat.clog 2 (N+2)+1) ^ 2 ≤ 64 * Nat.clog 2 (N+2) := by
  let t := Nat.clog 2 (N+2)
  have ht : 0 < t := Nat.clog_pos (by decide) (by omega)
  have h := Binary.polynomial_le (Nat.clog 2 (t+1)) 2
  have he := Binary.pow_clog_le (x := t+1) (by omega)
  refine (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (h.trans ?_)
  change 16 * 2 ^ Nat.clog 2 (t+1) ≤ 64 * t
  omega

def coefficient (k c : ℕ) := c * 2 * (k+2)^2

theorem domain_exponent {t d N k : ℕ} (h : t ≤ domain d N ^ k) (c : ℕ) :
    c * Nat.clog 2 (t+2)^2 ≤ coefficient k c * Nat.clog 2 (d+2)^2 +
      (64 * coefficient k c) * Nat.clog 2 (N+2) := by
  let x := Nat.clog 2 (d+2)
  let y := Nat.clog 2 (Nat.clog 2 (N+2)+1)
  have hxy : (x+y)^2 ≤ 2 * (x^2 + 64 * Nat.clog 2 (N+2)) := by
    have hy : y^2 ≤ 64 * Nat.clog 2 (N+2) := loglog_square N
    nlinarith [sq_nonneg ((x : ℤ) - y)]
  refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (log_domain h) 2)).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ hxy)).trans ?_
  unfold coefficient x
  exact le_of_eq (by ring)

theorem direct_search {t d N k : ℕ} (h : t ≤ domain d N ^ k) (c : ℕ) :
    2^(c * Nat.clog 2 (t+2)^2) ≤
      LogSquaredBudget (coefficient k c) (128 * coefficient k c) N d := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (domain_exponent h c)).trans ?_
  rw [pow_add, Nat.mul_comm (64 * _), pow_mul 2 (Nat.clog 2 (N+2)), LogSquaredBudget]
  have hN : 2 ^ Nat.clog 2 (N+2) ≤ (N+2)^2 :=
    (Binary.pow_clog_le (by omega)).trans (by nlinarith)
  have ht := Nat.pow_le_pow_left hN (64 * coefficient k c)
  rw [← pow_mul (N+2), ← Nat.mul_assoc 2] at ht
  exact Nat.mul_le_mul_left _ ht

end GI.LogSquaredBudget

namespace GI.LogSquaredBudget

theorem domain_le (d N : ℕ) : domain d N ≤ LogSquaredBudget 1 2 N d := by
  unfold domain LogSquaredBudget
  rw [one_mul]
  apply Nat.mul_le_mul
  · exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_self_pow (by decide) _))
  · have h := Nat.clog_le_of_le_pow (b := 2) (x := N+2) (y := N+2) Nat.lt_two_pow_self.le
    nlinarith

end GI.LogSquaredBudget
