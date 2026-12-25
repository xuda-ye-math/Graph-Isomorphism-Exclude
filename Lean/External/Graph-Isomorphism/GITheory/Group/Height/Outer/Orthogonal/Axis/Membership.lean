module

public import GITheory.Group.Height.Outer.Orthogonal.Shear
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Reflection
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Block

@[expose] public section

/-!
# Orthogonal translations in the derived isometry group

A reflection carrying a vector to its translate by a nonsingular
vector yields the corresponding shear as a commutator. In dimension
at least three the singular parameters are differences of nonsingular
ones. For smaller complements the nontrivial torus suffices.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap
open scoped commutatorElement

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] {R : QuadraticForm F Z}

theorem block_shear {g : Z ≃ₗ[F] Z} (hg : g ∈ group R) (x : Z) :
    block g * shear R x 1 = shear R (g x) 1 * block g := by
  have he := (mem_group _ _).mp hg
  have hp (y : Z) : polar R (g y) (g x) = polar R y x := by
    rw [polar,← map_add,he,he,he,polar]
  apply LinearEquiv.ext
  intro v
  simp only [mul_apply_eq_comp,shear_apply,move,block_apply,he,hp,map_add,map_smul]

theorem anisotropic_shift_mem (hr : R.polarBilin.Nondegenerate) {x : Z} (hx : R x ≠ 0) :
    shear R x 1 ∈ Omega R := by
  obtain ⟨z,hz⟩ : ∃ z, polar R x z ≠ 0 := by
    by_contra! h
    exact hx (by rw [hr.1 x h,map_zero])
  let y := (-R x / polar R x z) • z
  have hy : polar R x y = -R x := by
    rw [show y = _ from rfl,polar_smul_right,smul_eq_mul,div_mul_cancel₀ _ hz]
  have he : ⁅block (reflect R x hx),shear R y 1⁆ = shear R x 1 := by
    rw [commutatorElement_def,block_shear (reflect_mem R x hx),mul_inv_cancel_right,
      reflect_apply,hy,neg_div,div_self hx,neg_one_smul,sub_neg_eq_add,add_comm y x,
      shear_sum,mul_inv_cancel_right]
  exact he ▸ Subgroup.commutator_mem_commutator (block_mem (reflect_mem R x hx))
    (shear_mem R y 1)

theorem shift_mem [Finite F] [Finite Z] (hr : Regular R) (x : Z) :
    shear R x 1 ∈ Omega R := by
  rcases hr.size with hf|hd
  · obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    apply shear_derived R x c _ 1
    intro he
    rw [show c = 1 from Units.ext he,orderOf_one,Nat.card_units] at hc
    omega
  by_cases hx : R x = 0
  · obtain ⟨y,hy,hny⟩ := exists_anisotropic_perp hr.nondeg (by omega) x
    have hn : R (x+y) ≠ 0 := by rwa [QuadraticMap.map_add R,hx,hy,zero_add,add_zero]
    have he := anisotropic_shift_mem hr.nondeg hn
    rw [shear_sum] at he
    exact ((Omega R).mul_mem_cancel_right (anisotropic_shift_mem hr.nondeg hny)).mp he
  exact anisotropic_shift_mem hr.nondeg hx

end GI.Height.OuterBudget.Quad
