module

public import GITheory.Bound.Enumeration.Scale
public import GIModel.LogSquared

@[expose] public section

/-! # Moving a temporary workspace bound to the parameter factor -/

namespace GIE.Machine

open GI

theorem size_scale (n u t : ℕ) (hu : 1 ≤ u) (ht : t ≤ u) :
    t + n + 2 ≤ u * (n + 2)^2 := by
  have p := ht.trans (Nat.le_mul_of_pos_right u (by omega : 0 < n+2))
  have q := Nat.le_mul_of_pos_left (n+2) hu
  calc
    t + n + 2 ≤ u * (n + 2) * 2 := by omega
    _ ≤ u * (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = u * (n + 2) ^ 2 := by rw [mul_assoc, pow_two]

theorem bit_scale (n u v a k : ℕ) (hv : v ≤ u * (n + 2)^2) :
    2^a * v^k ≤ u^k * (n+2)^(a+2*k) := by
  calc
    2 ^ a * v ^ k ≤ (n + 2) ^ a * (u * (n + 2) ^ 2) ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) a) (Nat.pow_le_pow_left hv k)
    _ = u ^ k * (n + 2) ^ (a + 2 * k) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring

def factorialScale (k b : ℕ) := 2 ^ (k * (b * Nat.clog 2 (b + 2)))

theorem factorial_price (n b a k : ℕ) :
    LogSquaredBudget a k (b.factorial + n) 0 ≤ factorialScale k b * (n+2)^(a+2*k) := by
  rw [LogSquaredBudget, show Nat.clog 2 (0+2) = 1 by decide, one_pow, Nat.mul_one]
  have he : Enumeration.workScale b ^ k = factorialScale k b := by
    unfold Enumeration.workScale Enumeration.degreeExponent factorialScale
    ring
  rw [← he]
  exact bit_scale _ _ _ _ _ (size_scale n _ _ (Enumeration.work_pos b)
    (Enumeration.factorial_le_work b))

end GIE.Machine
