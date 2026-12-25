module

public import GITheory.LogSquared.Classical.Alternating

@[expose] public section

/-!
# The odd-field symplectic parabolic in one hyperbolic plane

Coordinates are the coefficient of e, the perpendicular component,
and the coefficient of f. The product calculation keeps the central
parameter visible, including its sign.
-/

namespace GI.LogSquared.Classical.Twist.Data.Alternating

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] (b : Alternating F V)

def plane (x y : F × V × F) : F :=
  x.1 * y.2.2 - x.2.2 * y.1 + b.value x.2.1 y.2.1

def shear (z : V) (t : F) (x : F × V × F) : F × V × F :=
  (x.1 + b.value z x.2.1 + t*x.2.2, x.2.1 + x.2.2 • z, x.2.2)

theorem shear_zero (x : F × V × F) : b.shear 0 0 x = x := by simp [shear]

theorem shear_add (z : V) (t : F) (x y : F × V × F) :
    b.shear z t (x+y) = b.shear z t x + b.shear z t y := by
  ext <;> simp only [shear,Prod.fst_add,Prod.snd_add,map_add,mul_add,add_smul] <;> abel

variable (h : ∀ (z : V) (a : F) (x : V), b.value z (a • x) = a * b.value z x)

include h

theorem shear_mul (z w : V) (t r : F) (x : F × V × F) :
    b.shear z t (b.shear w r x) = b.shear (z+w) (t+r+b.value z w) x := by
  apply Prod.ext
  · simp only [shear,map_add b.value,AddMonoidHom.add_apply,map_add,h]
    ring
  apply Prod.ext
  · simp only [shear,smul_add]
    abel
  rfl

theorem shear_smul (z : V) (t a : F) (x : F × V × F) :
    b.shear z t (a • x) = a • b.shear z t x := by
  apply Prod.ext
  · simp only [shear,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h]
    ring
  apply Prod.ext
  · simp only [shear,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_add,mul_smul]
  rfl

theorem shear_isometry (z : V) (t : F) (x y : F × V × F) :
    b.plane (b.shear z t x) (b.shear z t y) = b.plane x y := by
  have left (a : F) (u : V) : b.value (a • z) u = a * b.value z u := by
    rw [b.skew,h,b.skew u z]
    ring
  simp only [plane,shear,map_add b.value,AddMonoidHom.add_apply,map_add,h,left,b.alt,
    b.skew x.2.1 z]
  ring

theorem shear_equiv (z : V) (t : F) :
    ∃ e : (F × V × F) ≃ₗ[F] (F × V × F), (∀ x, e x = b.shear z t x) ∧
      ∀ x y, b.plane (e x) (e y) = b.plane x y := by
  refine ⟨{ toFun := b.shear z t
            invFun := b.shear (-z) (-t)
            map_add' := b.shear_add z t
            map_smul' := b.shear_smul h z t
            left_inv := ?_
            right_inv := ?_ },fun _ => rfl,b.shear_isometry h z t⟩
  · intro x
    rw [b.shear_mul h]
    simp [b.alt,shear_zero]
  intro x
  rw [b.shear_mul h]
  simp [b.alt,shear_zero]

end GI.LogSquared.Classical.Twist.Data.Alternating
