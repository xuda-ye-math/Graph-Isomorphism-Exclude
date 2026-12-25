module

public import GITheory.Group.Orthogonal.Coordinates

@[expose] public section

/-!
# The additive root in one orthogonal hyperbolic plane

The complementary vector need not be anisotropic. Its contribution
to the first coordinate is compensated by the polar cross term and
the quadratic term, so the formula works also in characteristic two.
-/

namespace GI.Orthogonal

open QuadraticMap
variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

abbrev Model (F Z : Type*) := (F × F) × Z

variable (R : QuadraticForm F Z) (v : Z)

def form (x : Model F Z) : F := x.1.1 * x.1.2 + R x.2

def move (a : F) (x : Model F Z) : Model F Z :=
  ((x.1.1 - a * polar R x.2 v - x.1.2 * a^2 * R v,x.1.2),
    x.2 + (x.1.2 * a) • v)

theorem move_add (a b : F) (x : Model F Z) :
    move R v (a+b) x = move R v a (move R v b x) := by
  simp only [move,polar_add_left,polar_smul_left,polar_self,two_smul,smul_eq_mul]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · ring
  · rw [mul_add,add_smul,add_comm (_ • v),add_assoc]

theorem move_zero (x : Model F Z) : move R v 0 x = x := by simp [move]

def shear (a : F) : Model F Z ≃ₗ[F] Model F Z where
  toFun := move R v a
  map_add' x y := by
    simp only [move,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,polar_add_left]
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ring
    · simp only [add_mul,add_smul]; abel
  map_smul' c x := by
    simp only [move,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,polar_smul_left,RingHom.id_apply,smul_eq_mul]
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ring
    · rw [smul_add,← mul_smul,mul_assoc c x.1.2 a]
  invFun := move R v (-a)
  left_inv x := by rw [← move_add,neg_add_cancel,move_zero]
  right_inv x := by rw [← move_add,add_neg_cancel,move_zero]

theorem shear_apply (a : F) (x : Model F Z) : shear R v a x = move R v a x := rfl

theorem shear_add (a b : F) : shear R v (a+b) = shear R v a * shear R v b :=
  LinearEquiv.ext (move_add R v a b)

theorem shear_zero : shear R v 0 = 1 := LinearEquiv.ext (move_zero R v)

theorem shear_mul_inv (a b : F) :
    shear R v a * (shear R v b)⁻¹ = shear R v (a-b) := by
  rw [mul_inv_eq_iff_eq_mul,← shear_add,sub_add_cancel]

theorem shear_injective (hv : v ≠ 0) : Function.Injective (shear R v) := by
  intro a b h
  have he := congrArg (fun g : Model F Z ≃ₗ[F] Model F Z => (g ((0,1),0)).2) h
  simpa [shear_apply,move,smul_left_inj hv] using he

theorem shear_mem (a : F) : shear R v a ∈ group (form R) := by
  apply (mem_group _ _).mpr
  intro x
  simp only [shear_apply,move,form,QuadraticMap.map_add R,QuadraticMap.map_smul,
    polar_smul_right,smul_eq_mul]
  ring

end GI.Orthogonal
