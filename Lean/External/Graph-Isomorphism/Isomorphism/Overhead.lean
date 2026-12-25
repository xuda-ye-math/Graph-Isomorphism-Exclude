module

public import GIModel.Cost
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A uniform polynomial simulation overhead

The size of the degree register is charged even when it exceeds the
entire permutation input. Simulation may also read the whole input and
recompress the answer. No exponent depends on the two input parameters.
-/

namespace GI

theorem Budget.dominates {a b n d q : ℕ} (hq : q ≤ Budget 1 a b n d) :
    n + 2 + d + q ≤ 3 * Budget 1 (a+1) (b+1) n d := by
  let z := 2 ^ ((a+1)*d*loglogUp d)
  let x := (n+2)^(b+1)
  have hd : d ≤ (a+1)*d*loglogUp d :=
    (Nat.le_mul_of_pos_left d (Nat.succ_pos a)).trans
      (Nat.le_mul_of_pos_right _ (by unfold loglogUp; omega))
  have hdz : d ≤ z := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) hd)
  have hnx : n+2 ≤ x := by
    rw [show x = (n+2) ^ b * (n+2) from Nat.pow_succ _ _]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hz : 0 < z := Nat.pow_pos (by decide)
  have hx : 0 < x := by omega
  have hl : n+2 ≤ z*x := hnx.trans (Nat.le_mul_of_pos_left _ hz)
  have hr : d ≤ z*x := hdz.trans (Nat.le_mul_of_pos_right _ hx)
  have hs : q ≤ z*x := by
    rw [Budget, Nat.one_mul] at hq
    exact hq.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  rw [Budget, Nat.one_mul]
  change _ ≤ 3 * (z*x)
  omega

theorem Budget.overhead {a b n d q : ℕ} (A k : ℕ) (hq : q ≤ Budget 1 a b n d) :
    A * (n+2+d+q)^k ≤ Budget (A*3^k) ((a+1)*k) ((b+1)*k) n d := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (dominates hq) k)).trans ?_
  rw [Budget, Budget, Nat.one_mul, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show ((a+1)*d*loglogUp d)*k = (a+1)*k*d*loglogUp d by ring]
  exact le_of_eq (by ring)

end GI
