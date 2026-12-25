module

public import GITheory.Group.Wilson.Action.Torus.Basic
public import GITheory.Group.Wilson.Action.Characters

@[expose] public section

/-!
# Conjugating the two simple root groups by the split torus

The long parameter scales by the quotient of the two diagonal
parameters. On the short group the second parameter has the product
of the first character and its twist as its multiplier.
-/

namespace GI.Wilson

open Point

variable {F : Type*} [Field F] [CharP F 2]

theorem scale_long (τ : F ≃+* F) (a b : Fˣ) (u : F) :
    torus τ a b * long τ u * (torus τ a b)⁻¹ = long τ ((a/b : Fˣ).val * u) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply LinearEquiv.ext
  intro x
  funext i
  cases i <;> simp only [mul_apply_eq_comp,long_apply,torus_apply,shear] <;>
    simp [weight,image_apply] <;> field_simp

variable {τ : F ≃+* F}

theorem scale_short (hτ : Twist τ) (a b : Fˣ) (u v : F) :
    torus τ a b * swift hτ u v * (torus τ a b)⁻¹ =
      swift hτ ((shortChar τ a b : F)*u)
        ((shortChar τ a b : F)*τ (shortChar τ a b : F)*v) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply LinearEquiv.ext
  intro x
  funext i
  cases i <;> simp only [mul_apply_eq_comp,swift_apply,torus_apply,shortMap] <;>
    simp [weight,shortChar,image_apply,hτ a,hτ b] <;> field_simp

end GI.Wilson
