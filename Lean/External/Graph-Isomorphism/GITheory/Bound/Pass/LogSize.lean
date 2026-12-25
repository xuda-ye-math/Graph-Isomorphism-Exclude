module

public import GITheory.Bound.Cost.Polynomial
public import GITheory.Bound.Pass.Quartic.Allowance
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# I2. Current-top logarithms

The size estimates for local domains use P-polynomials. After a logarithm
the parameter is only d + 2 + clog₂ N. This smaller scale is necessary for
the first projected part of each request of the trivial-top pass.
-/

namespace GI.Bound

namespace Monomial

variable {x y : ℕ}

theorem log_product (x y : ℕ) :
    Nat.clog 2 (x * y) ≤ Nat.clog 2 x + Nat.clog 2 y := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem log_power (x y : ℕ) : Nat.clog 2 (x ^ y) ≤ Nat.clog 2 x * y := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem log_factorial (x : ℕ) : Nat.clog 2 x.factorial ≤ x ^ 2 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_two, Nat.pow_mul]
  exact le_trans (Nat.factorial_le_pow _) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

end Monomial

namespace CurrentTop

def eta (d : ℕ) := max 2 (Nat.clog 2 d.factorial)

def parameter (d N : ℕ) := d + 2 + Nat.clog 2 N

variable {d N b : ℕ} {p : Monomial}

theorem parameter_min (d N : ℕ) : 2 ≤ parameter d N :=
  le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem eta_le : eta d ≤ parameter d N ^ 2 := by
  apply max_le
  · exact le_trans (parameter_min _ _) (Nat.le_self_pow (by decide) _)
  · exact le_trans (Monomial.log_factorial _) (Nat.pow_le_pow_left
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) _)

theorem log_domain (h : b ≤ p.eval (Scales.mk d).P N) :
    Nat.clog 2 b ≤ (p.param + p.size) * parameter d N ^ 2 := by
  let sc := Scales.mk d
  let D := parameter d N
  have hr : sc.r ≤ D := le_trans
    (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : d + 2 ≤ 2 ^ (d + 2)))
    (Nat.le_add_right _ _)
  have hn : Nat.clog 2 N ≤ D ^ 2 :=
    le_trans (Nat.le_add_left _ _) (Nat.le_self_pow (by decide) _)
  rw [Nat.add_mul, Nat.mul_comm p.param, Nat.mul_comm p.size]
  exact le_trans (Nat.clog_mono_right 2 h)
    (le_trans (p.log_eval sc N)
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _))
        (Nat.mul_le_mul_right _ hn)))

/-- The older estimates with a coefficient of either 32 or 64 still fit. -/
theorem terminal_allowance (d b : ℕ) :
    64 * eta d * Nat.clog 2 b ≤ allowance d b :=
  allowance_factor (by decide) (eta_le (N := b))

theorem primitive_allowance (d b : ℕ) :
    32 * eta d * Nat.clog 2 b ≤ allowance d b :=
  allowance_factor (by decide) (eta_le (N := b))

/-- The same increment pays for each new action and for the last cyclic index. -/
def increment (p : Monomial) (d N : ℕ) :=
  2 ^ 20 * (p.param + p.size + 1) ^ 4 * parameter d N ^ 8

theorem allowance_bound (h : b ≤ p.eval (Scales.mk d).P N) :
    allowance d b ≤ increment p d N :=
  allowance_estimate (Nat.le_add_right _ _) (log_domain h)

theorem increment_bound (h : b ≤ p.eval (Scales.mk d).P N) :
    64 * eta d * Nat.clog 2 b ≤ increment p d N :=
  (terminal_allowance d b).trans (allowance_bound h)

theorem primitive_bound (h : b ≤ p.eval (Scales.mk d).P N) :
    32 * eta d * Nat.clog 2 b ≤ increment p d N :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) (increment_bound h)

def coefficient (p : Monomial) := (2 ^ 63 + 1) * (2 ^ 20 * (p.param + p.size + 1) ^ 4)

def exponent (p : Monomial) := Nat.clog 2 (coefficient p) + 9

theorem total_bound {n : ℕ} (hn : n ≤ 2 ^ 63 * Nat.log 2 N) :
    (n + 1) * increment p d N ≤ parameter d N ^ exponent p := by
  let D := parameter d N
  have hd : 2 ≤ D := parameter_min _ _
  have hl : Nat.log 2 N ≤ D := le_trans (Nat.log_le_clog _ _) (Nat.le_add_left _ _)
  have h₁ : n + 1 ≤ (2 ^ 63 + 1) * D := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (le_trans hn (Nat.mul_le_mul_left _ hl)) (by omega)
  have h₂ : coefficient p ≤ D ^ Nat.clog 2 (coefficient p) :=
    le_trans (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left hd _)
  calc
    _ ≤ (2 ^ 63 + 1) * D * increment p d N := Nat.mul_le_mul_right _ h₁
    _ = coefficient p * D ^ 9 := by
      rw [coefficient, increment, Nat.pow_succ' (n := 8), ← Nat.mul_assoc, Nat.mul_right_comm _ D,
        Nat.mul_assoc _ D]
    _ ≤ D ^ Nat.clog 2 (coefficient p) * D ^ 9 := Nat.mul_le_mul_right _ h₂
    _ = _ := (Nat.pow_add _ _ _).symm

end CurrentTop

end GI.Bound
