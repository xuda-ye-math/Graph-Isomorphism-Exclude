module

public import GIReduce.LogSquared.Coordinates.Cutoff
public import GITheory.Bound.LogSquared.Domain

@[expose] public section

/-!
# The scalar comparison parameters fit the squared-logarithm rate
-/

namespace GI.LogSquared.Coordinates

namespace Cutoff

def width (d m : ℕ) := max (threshold m) (32 * Nat.clog 2 (d+2))

theorem slots_upper (m : ℕ) : slots m ≤ 129 * Nat.clog 2 (m+2) := by
  have : 0 < Nat.clog 2 (m+2) := Nat.clog_pos (by decide) (by omega)
  unfold slots
  omega

theorem threshold_lower (m : ℕ) : 3 ≤ threshold m := by
  have h : 2^2 < slots m + 2 := by have : 64 ≤ slots m := le_max_left _ _; omega
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr h

theorem threshold_upper (m : ℕ) :
    threshold m ≤ 8 + Nat.clog 2 (Nat.clog 2 (m+2)+1) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 (m+2)+1)
  have h := slots_upper m
  omega

theorem threshold_square (m : ℕ) : threshold m ^ 2 ≤ 256 * Nat.clog 2 (m+2) := by
  have h := GI.LogSquaredBudget.loglog_square m
  have hp : 0 < Nat.clog 2 (m+2) := Nat.clog_pos (by decide) (by omega)
  apply (Nat.pow_le_pow_left (threshold_upper m) 2).trans
  have he (x : ℕ) : (8+x)^2 ≤ 128 + 2*x^2 := by nlinarith [sq_nonneg ((x : ℤ) - 8)]
  exact (he _).trans (by omega)

theorem width_square (d m : ℕ) :
    slots m + width d m ^ 2 ≤
      1024 * Nat.clog 2 (d+2)^2 + 385 * Nat.clog 2 (m+2) := by
  have hs := slots_upper m
  have ht := threshold_square m
  unfold width
  rcases le_total (threshold m) (32 * Nat.clog 2 (d+2)) with h|h
  · rw [max_eq_right h,mul_pow]
    omega
  · rw [max_eq_left h]
    omega

set_option exponentiation.threshold 1024 in
theorem expense (d m : ℕ) :
    2^(slots m + width d m ^ 2) ≤ GI.LogSquaredBudget 1024 770 m d := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (width_square d m)).trans
  rw [pow_add, mul_comm 385, pow_mul 2 (Nat.clog 2 (m+2)), GI.LogSquaredBudget]
  have h : 2 ^ Nat.clog 2 (m+2) ≤ (m+2)^2 :=
    (GI.Binary.pow_clog_le (by omega)).trans (by nlinarith)
  rw [show 770 = 2*385 by rfl,pow_mul (m+2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
end Cutoff

end GI.LogSquared.Coordinates

