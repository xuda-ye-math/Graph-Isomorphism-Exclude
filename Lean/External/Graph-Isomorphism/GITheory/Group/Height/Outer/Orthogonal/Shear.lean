module

public import GITheory.Group.Height.Outer.Orthogonal.Form

@[expose] public section

/-!
# Addition of orthogonal translations

The vector parameter varies over the whole tail space. The associated
projective translations are the shears with scalar parameter one.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

theorem shear_sum (R : QuadraticForm F Z) (x y : Z) :
    shear R (x+y) 1 = shear R x 1 * shear R y 1 := by
  apply LinearEquiv.ext
  intro v
  simp only [mul_apply_eq_comp,shear_apply,move,polar_add_right,polar_add_left,
    polar_smul_left,QuadraticMap.map_add R x y,one_pow,mul_one,one_mul,smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · rw [polar_comm R y x]
    ring
  rw [smul_add,add_comm (_ • x),add_assoc v.2]

@[simp] theorem shear_origin (R : QuadraticForm F Z) : shear R 0 1 = 1 := by
  exact mul_left_cancel ((shear_sum R 0 0).symm.trans (by rw [zero_add,mul_one]))

theorem shear_scalar (R : QuadraticForm F Z) (x : Z) (c : F) :
    shear R (c • x) 1 = shear R x c := by
  apply LinearEquiv.ext
  intro v
  simp only [shear_apply,move,polar_smul_right,QuadraticMap.map_smul,one_pow,mul_one,one_mul,
    smul_eq_mul,smul_smul]
  exact Prod.ext (Prod.ext (by ring) rfl) rfl

theorem shear_point (R : QuadraticForm F Z) (x y : Z) :
    shear R x 1 (point R y) = point R (x+y) := by
  rw [← shear_right,← mul_apply_eq_comp,← shear_sum,shear_right]

theorem point_injective (R : QuadraticForm F Z) : Function.Injective (point R) :=
  fun _ _ h => congrArg Prod.snd h

theorem shear_inj (R : QuadraticForm F Z) : Function.Injective (fun x => shear R x 1) := by
  intro x y he
  change shear R x 1 = shear R y 1 at he
  apply point_injective R
  rw [← shear_right,← shear_right,he]

end GI.Height.OuterBudget.Quad
