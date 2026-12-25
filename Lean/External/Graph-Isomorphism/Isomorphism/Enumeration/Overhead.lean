module

public import GIModel.Enumeration
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial simulation overhead

A fixed polynomial in the packet size, internal degree and cost of the
subroutine remains within an enumeration budget. The comparison holds
at every degree, including zero.
-/

open GI.Enumeration

namespace GI.EnumerationBudget

theorem dominates {C a b n d q : ℕ} (hq : q ≤ EnumerationBudget C a b n d) :
    n + 2 + d + q ≤ EnumerationBudget (C + 2) (a + 1) (b + 1) n d := by
  let z := 2 ^ ((a + 1) * degreeExponent d)
  let x := (n + 2) ^ (b + 1)
  have hd : d ≤ (a + 1) * degreeExponent d :=
    (Nat.le_mul_of_pos_right d (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < d + 2))).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hdz : d ≤ z := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hd)
  have hnx : n + 2 ≤ x := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn : n + 2 ≤ z * x := hnx.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have hd' : d ≤ z * x := hdz.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hq' : q ≤ C * (z * x) := by
    rw [EnumerationBudget, Nat.mul_assoc] at hq
    exact hq.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))))
  rw [EnumerationBudget, Nat.mul_assoc, Nat.add_mul]
  change _ ≤ C * (z * x) + 2 * (z * x)
  omega

theorem overhead {C a b n d q : ℕ} (A k : ℕ) (hq : q ≤ EnumerationBudget C a b n d) :
    A * (n + 2 + d + q) ^ k ≤
      EnumerationBudget (A * (C + 2) ^ k) ((a + 1) * k) ((b + 1) * k) n d := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dominates hq) k)).trans ?_
  rw [EnumerationBudget, EnumerationBudget, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show (a + 1) * degreeExponent d * k = (a + 1) * k * degreeExponent d by ring]
  exact le_of_eq (by ring)

end GI.EnumerationBudget
