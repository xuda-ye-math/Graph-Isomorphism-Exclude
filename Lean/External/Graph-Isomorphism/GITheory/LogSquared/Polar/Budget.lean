module

public import GITheory.LogSquared.Polar.Dimensions

@[expose] public section

/-!
# Charging the polar construction to the width of the original action

The only large parameter in these estimates is the ambient vector
count. The supported core carries a loss measured before any basis
changes. All exponents below are sufficient absolute constants.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
variable {q m n k l t B E : ℕ}

def baseCost : ℕ := 20000
def exponent : ℕ := 10000

structure Scale (q m n k l t : ℕ) : Prop where
  positive : 0 < q
  vectors : q^m ≤ n
  index : t ≤ n
  rank : k ≤ l
  lower : 2*l ≤ m
  upper : m ≤ 2*l + 2
  core : q^(l*l) ≤ q^(k*k) * (q^l)^baseCost * t^exponent

def allowance : ℕ := 20000
def total : ℕ := 40004

namespace Scale

variable (S : Scale q m n k l t)
include S

theorem pos : 0 < n := (pow_pos S.positive _).trans_le S.vectors

theorem half : q^(l*l) ≤ q^(k*k)*n^allowance := by
  have h₁ : (q^l)^2 ≤ n := by
    rw [← pow_mul,Nat.mul_comm l]
    exact (Nat.pow_le_pow_right S.positive S.lower).trans S.vectors
  have h₂ : (q^l)^baseCost ≤ n^exponent := by
    rw [show baseCost = 2*exponent by decide,pow_mul (q^l)]
    exact Nat.pow_le_pow_left h₁ _
  apply S.core.trans
  rw [mul_assoc]
  have he : allowance = exponent + exponent := rfl
  rw [he,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left S.index _))

theorem whole : q^((m+1).choose 2) ≤ n^total * q^(4*k.choose 2) := by
  have hk : q^(2*k) ≤ n :=
    (Nat.pow_le_pow_right S.positive
      ((Nat.mul_le_mul_left 2 S.rank).trans S.lower)).trans S.vectors
  calc
    _ ≤ q^(2*(l*l)+3*m) := Nat.pow_le_pow_right S.positive (tails S.upper)
    _ = (q^(l*l))^2 * (q^m)^3 := by
      rw [pow_add,← pow_mul,← pow_mul,Nat.mul_comm (l*l),Nat.mul_comm m]
    _ ≤ (q^(k*k)*n^allowance)^2 * n^3 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left S.half _) (Nat.pow_le_pow_left S.vectors _)
    _ = q^(4*k.choose 2) * q^(2*k) * (n^allowance)^2 * n^3 := by
      rw [mul_pow,← pow_mul q,← pow_add,triangular k]
      congr 3
      ring
    _ ≤ q^(4*k.choose 2) * n * (n^allowance)^2 * n^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
    _ = _ := by
      rw [mul_assoc (q^_),mul_assoc (q^_),← pow_mul,← pow_succ',← pow_add,mul_comm]
      rfl

theorem fixer : q^((2*k+1).choose 2) ≤ (q^m)^2 * q^(4*k.choose 2) := by
  rw [paired,← pow_mul,← pow_add]
  have := S.rank
  have := S.lower
  apply Nat.pow_le_pow_right S.positive
  omega

end Scale
end GI.LogSquared.Polar
