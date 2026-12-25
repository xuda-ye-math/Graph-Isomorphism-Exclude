module

public import GITheory.FPT.Scale

@[expose] public section

/-!
# Common price coefficients

The slope squared and the large-factor threshold scale with the fourth power.
The alternating logarithm scales with the third power. This preserves both
the fourth-power inequality for alternating factors and the margin for the
square root of the quadratic primitive volume.
-/

noncomputable section

namespace GI.CFSG.Scale

def cube : ℕ := factor ^ 3
def fourth : ℕ := factor ^ 4

theorem cube_pos : 0 < cube := Nat.pow_pos factor_pos
theorem fourth_pos : 0 < fourth := Nat.pow_pos factor_pos

theorem cube_pow : cube ^ 4 = fourth ^ 3 := by
  rw [cube, fourth, ← pow_mul, ← pow_mul]

theorem fourth_mul : fourth * factor ^ 2 = cube ^ 2 := by
  rw [fourth, cube, ← pow_add, ← pow_mul]

theorem cube_eq : cube = 2 ^ (3 * shift) := by
  rw [cube, factor, ← pow_mul, Nat.mul_comm]

theorem fourth_eq : fourth = 2 ^ (4 * shift) := by
  rw [fourth, factor, ← pow_mul, Nat.mul_comm]

theorem factor_le_floor : factor ≤ floor := by
  rw [floor_eq]
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem floor_le_fourth : floor ≤ 2^64 * fourth := by
  rw [floor_eq, fourth]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right factor_pos (by decide))

theorem floor_le_cube : floor ≤ 2^64 * cube := by
  rw [floor_eq, cube]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right factor_pos (by decide))

end GI.CFSG.Scale
