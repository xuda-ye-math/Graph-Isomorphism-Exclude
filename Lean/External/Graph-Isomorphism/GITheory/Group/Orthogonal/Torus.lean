module

public import GITheory.Group.Orthogonal.Shear

@[expose] public section

/-!
# Squares of the orthogonal torus and the derived group

Exchanging the two isotropic lines inverts the torus. Hence all its
squares lie in the derived group, as do all the additive shears when
the field has a unit different from one.
-/

namespace GI.Orthogonal

open scoped commutatorElement
variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  (R : QuadraticForm F Z) (v : Z)

noncomputable def scale (Z : Type*) [AddCommGroup Z] [Module F Z] (c : Fˣ) :
    Model F Z ≃ₗ[F] Model F Z :=
  ((LinearEquiv.smulOfUnit c).prodCongr (LinearEquiv.smulOfUnit c⁻¹)).prodCongr
    (LinearEquiv.refl F Z)

theorem scale_apply (c : Fˣ) (x : Model F Z) :
    scale Z c x = ((c.val * x.1.1,c⁻¹.val * x.1.2),x.2) := rfl

noncomputable def exchange (F Z : Type*) [Field F] [AddCommGroup Z] [Module F Z] :
    Model F Z ≃ₗ[F] Model F Z :=
  (LinearEquiv.prodComm F F F).prodCongr (LinearEquiv.refl F Z)

theorem exchange_apply (x : Model F Z) :
    exchange F Z x = ((x.1.2,x.1.1),x.2) := rfl

theorem scale_mem (c : Fˣ) : scale Z c ∈ group (form R) := by
  apply (mem_group _ _).mpr
  intro x
  simp only [scale_apply,form,Units.val_inv_eq_inv_val]
  field_simp

theorem exchange_mem : exchange F Z ∈ group (form R) := by
  apply (mem_group _ _).mpr
  intro x
  simp [exchange_apply,form,mul_comm]

theorem scale_sq (c : Fˣ) : scale Z (c^2) ∈ ⁅group (form R),group (form R)⁆ := by
  have he : ⁅scale Z c,exchange F Z⁆ = scale Z (c^2) := by
    rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
    apply LinearEquiv.ext
    intro x
    simp only [mul_apply_eq_comp,scale_apply,exchange_apply,Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp <;> field_simp
  exact he ▸ Subgroup.commutator_mem_commutator (scale_mem R c) (exchange_mem R)

theorem scale_shear (c : Fˣ) (a : F) :
    scale Z c * shear R v a = shear R v (c.val * a) * scale Z c := by
  apply LinearEquiv.ext
  intro x
  simp only [mul_apply_eq_comp,scale_apply,shear_apply,move,Units.val_inv_eq_inv_val]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · dsimp
    field_simp
  · dsimp
    congr 2
    field_simp

theorem shear_derived (c : Fˣ) (hc : c.val ≠ 1) (a : F) :
    shear R v a ∈ ⁅group (form R),group (form R)⁆ := by
  let b := a / (c.val-1)
  have he : ⁅scale Z c,shear R v b⁆ = shear R v a := by
    rw [commutatorElement_def,scale_shear,mul_inv_cancel_right,shear_mul_inv,
      ← sub_one_mul,show (c.val-1) * b = a from mul_div_cancel₀ _ (sub_ne_zero.mpr hc)]
  exact he ▸ Subgroup.commutator_mem_commutator (scale_mem R c) (shear_mem R v b)

end GI.Orthogonal
