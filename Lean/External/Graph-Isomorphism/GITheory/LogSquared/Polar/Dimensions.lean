module

public import GITheory.LogSquared.Polar.Upper

@[expose] public section

/-!
# Dimension bookkeeping for a retained hyperbolic summand
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
variable {q m n k l t B E : ℕ}

theorem triangular (k : ℕ) : k*k = 2*k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem paired (k : ℕ) : (2*k+1).choose 2 = 4*k.choose 2 + 3*k := by
  have ha := triangular (2*k+1)
  have hb := triangular k
  nlinarith

theorem tails (hl : m ≤ 2*l+2) : (m+1).choose 2 ≤ 2*(l*l)+3*m := by
  have hh := Nat.mul_le_mul hl hl
  have h := triangular (m+1)
  by_cases hm : m ≤ 2*l
  · have hx := Nat.mul_le_mul hm hm
    nlinarith
  nlinarith

theorem small (hm : 9 ≤ m) (hk : k < 4) : k.choose 2 ≤ m :=
  (Nat.choose_le_choose 2 (show k ≤ 3 by omega)).trans ((by decide : (3:ℕ).choose 2 ≤ 9).trans hm)

end GI.LogSquared.Polar
