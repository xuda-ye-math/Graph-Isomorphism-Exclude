module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Selecting the local cover size

With corner dimension a, rectangle dimension r and w incidences per
center, it suffices to exceed the quotient of 2^s w r by a. Rounding
up strictly by one allows an integer test even when the quotient is
exact. The direct singleton alternative pays the same estimate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

def width (s w r a : ℕ) := 2^s * w * r / a + 1

variable {s w r a u t n m : ℕ}

theorem width_pos (s w r a : ℕ) : 1 ≤ width s w r a := Nat.succ_pos _

theorem small (ha : 0 < a) (hu : 0 < u) (lo : width s w r a * u ≤ n)
    (mass : t * n ≤ 2^s * (w * u)) : t * r < a := by
  have e : 2^s * w * r < width s w r a * a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have h : t * r * (width s w r a * u) < a * (width s w r a * u) := by
    calc
      _ = t * (width s w r a * u) * r := by ring
      _ ≤ t * n * r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
      _ ≤ 2^s * (w * u) * r := Nat.mul_le_mul_right _ mass
      _ = 2^s * w * r * u := by ring
      _ < width s w r a * a * u := Nat.mul_lt_mul_of_pos_right e hu
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right h

theorem price (ha : u*a ≤ m) (hr : w*u*r ≤ m)
    (hi : n ≤ max 1 (s^2) * width s w r a * u) :
    n*a ≤ 2^(3*s+1) * m := by
  have e : width s w r a * a ≤ 2^s * w * r + a := by
    rw [width,Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hs : max 1 (s^2) ≤ (2^s)^2 :=
    max_le (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  calc
    _ ≤ max 1 (s^2) * width s w r a * u * a := Nat.mul_le_mul_right _ hi
    _ = max 1 (s^2) * (u * (width s w r a * a)) := by ring
    _ ≤ (2^s)^2 * (u * (2^s * w * r + a)) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul_left _ e)
    _ = (2^s)^2 * (2^s * (w*u*r) + u*a) := by ring
    _ ≤ (2^s)^2 * (2^s * m + 2^s * m) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hr)
        (ha.trans (Nat.le_mul_of_pos_left _ (by positivity))))
    _ = _ := by rw [mul_comm 3 s,pow_succ 2 (s*3),pow_mul]; ring

end GI.Auxiliary.SingleExponential.Components.Aggregate
