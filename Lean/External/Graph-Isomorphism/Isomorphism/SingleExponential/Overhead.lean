module

public import GIModel.SingleExponential
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial simulation overhead

A fixed polynomial in the packet size, internal degree and cost of the
subroutine remains within a single-exponential budget. The comparison holds
at every degree, including zero.
-/

namespace GI.SingleExponentialBudget

theorem dominates {C a b n d q : ℕ} (hq : q ≤ SingleExponentialBudget C a b n d) :
    n + 2 + d + q ≤ SingleExponentialBudget (C + 2) (a + 1) (b + 1) n d := by
  let z := 2 ^ ((a + 1) * d)
  let x := (n + 2) ^ (b + 1)
  have hd : d ≤ (a + 1) * d := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hdz : d ≤ z := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hd)
  have hnx : n + 2 ≤ x := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn : n + 2 ≤ z * x := hnx.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hd' : d ≤ z * x := hdz.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hq' : q ≤ C * (z * x) := by
    rw [SingleExponentialBudget, Nat.mul_assoc] at hq
    exact hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
  rw [SingleExponentialBudget, Nat.mul_assoc, Nat.add_mul]
  change _ ≤ C * (z * x) + 2 * (z * x)
  omega

theorem overhead {C a b n d q : ℕ} (A k : ℕ) (hq : q ≤ SingleExponentialBudget C a b n d) :
    A * (n + 2 + d + q) ^ k ≤
      SingleExponentialBudget (A * (C + 2) ^ k) ((a + 1) * k) ((b + 1) * k) n d := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dominates hq) k)).trans ?_
  rw [SingleExponentialBudget, SingleExponentialBudget, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show (a + 1) * d * k = (a + 1) * k * d by ring]
  exact le_of_eq (by ring)

end GI.SingleExponentialBudget
