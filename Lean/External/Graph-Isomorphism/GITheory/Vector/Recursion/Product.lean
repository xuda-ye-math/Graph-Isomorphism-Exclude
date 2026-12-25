module

public import GITheory.Vector.Recursion.Tree
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combine an orbit estimate with a local branching bound

Each table has two coordinates, hence the square of the group
potential. Local requests are charged only once per ordered pair.
-/

namespace GI.Selection

variable {n p q c b f r k l u v : ℕ}

theorem combine_pairs (ht : n ≤ r^2 * b) (hr : r*q ≤ 2^(k*f) * p)
    (hb : b ≤ 2^(l*f)) :
    n*q^2 ≤ 2^((2*k+l)*f)*p^2 := by
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [mul_right_comm,← mul_pow]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hb).trans_eq ?_
  rw [mul_pow,← pow_mul,mul_right_comm,← pow_add]
  rw [mul_comm (k*f) 2,← mul_assoc,← add_mul]

theorem combine_step (h : n*q^2 ≤ 2^(c*f)*p^2) (hs : v+f ≤ u) :
    n * (q^2 * 2^(c*v)) ≤ p^2 * 2^(c*u) := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_comm _ (p^2),mul_assoc,← pow_add,← mul_add,add_comm f]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs))

end GI.Selection
