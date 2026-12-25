module

public import GITheory.Group.Ree.Action.Coordinates.Matrix

@[expose] public section

/-!
# Individual Ree generators as coordinate elements
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] (π : F ≃+* F)

theorem alpha_zero : alpha π 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alpha]

theorem beta_zero : beta π 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [beta]

variable [CharP F 3]

theorem shift_alpha_val (x : F) :
    (shift π x 0 0).val = (alpha_unit π x).unit := by
  apply Units.ext
  rw [shift_val,beta_zero,gamma_zero,mul_one,mul_one]
  rfl

theorem shift_beta_val (y : F) :
    (shift π 0 y 0).val = (beta_unit π y).unit := by
  apply Units.ext
  rw [shift_val,alpha_zero,gamma_zero,one_mul,mul_one]
  rfl

theorem shift_root (z : F) : shift π 0 0 z = root π z := by
  apply Subtype.ext
  apply Units.ext
  change (shift π 0 0 z).val.val = gamma π z
  rw [shift_val,alpha_zero,beta_zero,one_mul,one_mul]

theorem shift_root_add (z c : F) :
    shift π 0 0 z * shift π 0 0 c = shift π 0 0 (z + c) := by
  rw [shift_root,shift_root,shift_root]
  exact Subtype.ext (Units.ext (gamma_add π z c).symm)

end GI.Ree
