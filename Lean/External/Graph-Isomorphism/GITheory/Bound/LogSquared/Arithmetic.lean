module

public import GITheory.Bound.LogSquared.Scale

@[expose] public section

/-!
# Composition of charges with fixed exponents
-/

namespace GI.LogSquaredBudget

variable {N d x y a b e f : ℕ}

theorem product (hx : x ≤ LogSquaredBudget a b N d) (hy : y ≤ LogSquaredBudget e f N d) :
    x*y ≤ LogSquaredBudget (a+e) (b+f) N d := by
  refine (Nat.mul_le_mul hx hy).trans ?_
  unfold LogSquaredBudget
  rw [Nat.add_mul,pow_add,pow_add]
  exact le_of_eq (by ring)

theorem positive (a b N d : ℕ) : 0 < LogSquaredBudget a b N d := by
  unfold LogSquaredBudget
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))

theorem sum (hx : x ≤ LogSquaredBudget a b N d) (hy : y ≤ LogSquaredBudget e f N d) :
    x+y ≤ LogSquaredBudget (a+e) (b+f+1) N d := by
  have h₁ := product hx (le_refl (LogSquaredBudget e f N d))
  have h₂ := product (le_refl (LogSquaredBudget a b N d)) hy
  have left := (Nat.le_mul_of_pos_right x (positive _ _ _ _)).trans h₁
  have right := (Nat.le_mul_of_pos_left y (positive _ _ _ _)).trans h₂
  refine (Nat.add_le_add left right).trans ?_
  rw [← Nat.mul_two]
  unfold LogSquaredBudget
  rw [pow_succ (N+2) (b+f),← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem power (hx : x ≤ LogSquaredBudget a b N d) (k : ℕ) :
    x^k ≤ LogSquaredBudget (a*k) (b*k) N d := by
  refine (Nat.pow_le_pow_left hx k).trans ?_
  unfold LogSquaredBudget
  rw [mul_pow,← pow_mul,← pow_mul]
  exact le_of_eq (by rw [Nat.mul_right_comm a])

theorem constant (x N d : ℕ) : x ≤ LogSquaredBudget 0 x N d := by
  simp only [LogSquaredBudget,Nat.zero_mul,pow_zero,one_mul]
  exact Nat.lt_pow_self (by omega) |>.le

end GI.LogSquaredBudget
