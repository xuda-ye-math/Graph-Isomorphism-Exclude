module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

/-!
# Reflections on the orthogonal complement

A nonsingular vector defines an isometric reflection in every
characteristic. In dimension at least three a hyperplane always
contains such a vector, since a totally singular subspace is
contained in its orthogonal complement.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    (R : QuadraticForm F Z) (x : Z) (hx : R x ≠ 0)

noncomputable def reflect : Z ≃ₗ[F] Z :=
  Module.reflection (x := x) (f := (R x)⁻¹ • R.polarBilin x) (by
    rw [LinearMap.smul_apply,polarBilin_apply_apply,polar_self,smul_eq_mul,two_smul,
      mul_add,inv_mul_cancel₀ hx,one_add_one_eq_two])

theorem reflect_apply (y : Z) : reflect R x hx y = y - (polar R x y / R x) • x := by
  rw [reflect,Module.reflection_apply,LinearMap.smul_apply,polarBilin_apply_apply,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem reflect_mem : reflect R x hx ∈ group R := by
  apply (mem_group _ _).mpr
  intro y
  rw [reflect_apply,sub_eq_add_neg,← neg_smul,QuadraticMap.map_add R,
    QuadraticMap.map_smul,polar_smul_right,polar_comm R y,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

variable {R}

theorem exists_anisotropic_perp [Finite Z] (hr : R.polarBilin.Nondegenerate)
    (hd : 3 ≤ Module.finrank F Z) (x : Z) : ∃ y : Z, polar R x y = 0 ∧ R y ≠ 0 := by
  let _ := Module.Finite.of_finite (R := F) (M := Z)
  let W := (R.polarBilin x).ker
  by_contra! h
  have van (y : Z) (hy : y ∈ W) : R y = 0 := h y hy
  have le : W ≤ LinearMap.BilinForm.orthogonal R.polarBilin W := by
    intro y hy z hz
    rw [polarBilin_apply_apply,polar,van _ (W.add_mem hz hy),van z hz,van y hy]
    simp
  have he := Submodule.finrank_mono le
  rw [LinearMap.BilinForm.finrank_orthogonal hr] at he
  have hrk : Module.finrank F (R.polarBilin x).range + Module.finrank F W =
      Module.finrank F Z := LinearMap.finrank_range_add_finrank_ker _
  have hlo := Submodule.finrank_le (R.polarBilin x).range
  rw [Module.finrank_self] at hlo
  omega

end GI.Height.OuterBudget.Quad
