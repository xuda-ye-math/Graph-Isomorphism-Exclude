module

public import GITheory.Group.Height.Outer.Orthogonal.Basic

@[expose] public section

/-!
# Extending a complementary isometry

An isometry on the complement acts on the full space by fixing
both hyperbolic axes pointwise.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z} {g : Z ≃ₗ[F] Z}

def block (g : Z ≃ₗ[F] Z) : Model F Z ≃ₗ[F] Model F Z :=
  (LinearEquiv.refl F (F × F)).prodCongr g

theorem block_apply (g : Z ≃ₗ[F] Z) (x : Model F Z) :
    block g x = (x.1,g x.2) := rfl

theorem block_mem (h : g ∈ group R) : block g ∈ group (form R) := by
  apply (mem_group _ _).mpr
  intro x
  simp only [block_apply, form, (mem_group _ _).mp h]

theorem block_mul (g h : Z ≃ₗ[F] Z) : block (g*h) = block g * block h := rfl

theorem block_inv (g : Z ≃ₗ[F] Z) : block g⁻¹ = (block g)⁻¹ := rfl

end GI.Height.OuterBudget.Quad
