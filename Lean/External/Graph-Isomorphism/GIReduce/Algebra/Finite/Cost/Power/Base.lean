module

public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Uniform power bounds for natural-number expressions

The exponent is an output parameter. The constructors combine
input exponents using only natural-number arithmetic. In particular
the exponent of a sum is one more than the larger input exponent.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Power

structure Base where
  value : ℕ
  large : 16 ≤ value

class Bound (B : Base) (n : ℕ) (degree : outParam ℕ) : Type where
  bound : n ≤ B.value ^ degree

variable {B : Base} {x y k l : ℕ}

@[instance_reducible] def small (h : x ≤ B.value) : Bound B x 1 :=
  ⟨by rw [pow_one]; exact h⟩

theorem base_two (B : Base) : 2 ≤ B.value := (by decide : 2 ≤ 16).trans B.large

scoped instance boundMax [hx : Bound B x k] [hy : Bound B y l] : Bound B (max x y) (max k l) := by
  have hp : 0 < B.value := Nat.lt_of_succ_lt (base_two B)
  exact ⟨max_le (hx.bound.trans (Nat.pow_le_pow_right hp (le_max_left _ _)))
    (hy.bound.trans (Nat.pow_le_pow_right hp (le_max_right _ _)))⟩

scoped instance boundMul [hx : Bound B x k] [hy : Bound B y l] : Bound B (x*y) (k+l) :=
  ⟨by rw [pow_add]; exact Nat.mul_le_mul hx.bound hy.bound⟩

scoped instance boundAdd [hx : Bound B x k] [hy : Bound B y l] :
    Bound B (x+y) (max k l+1) := by
  let h : Bound B (max x y) (max k l) := inferInstance
  refine ⟨?_⟩
  rw [pow_succ]
  apply (Nat.add_le_add (le_max_left x y) (le_max_right x y)).trans
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul h.bound (base_two B)

scoped instance boundPow (n : ℕ) [hx : Bound B x k] : Bound B (x^n) (k*n) :=
  ⟨by rw [pow_mul]; exact Nat.pow_le_pow_left hx.bound n⟩

scoped instance boundZero : Bound B 0 0 := ⟨Nat.zero_le _⟩
scoped instance boundOne : Bound B 1 0 := ⟨by rw [pow_zero]⟩
scoped instance boundTwo : Bound B 2 1 := small (base_two B)
scoped instance boundThree : Bound B 3 1 := small ((by decide : 3 ≤ 16).trans B.large)
scoped instance boundFour : Bound B 4 1 := small ((by decide : 4 ≤ 16).trans B.large)
scoped instance boundFive : Bound B 5 1 := small ((by decide : 5 ≤ 16).trans B.large)
scoped instance boundSeven : Bound B 7 1 := small ((by decide : 7 ≤ 16).trans B.large)
scoped instance boundNine : Bound B 9 1 := small ((by decide : 9 ≤ 16).trans B.large)

end GI.FiniteAlgebra.Dispatch.Cost.Power
