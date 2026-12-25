module

public import GITheory.Position.Batches.Maps

@[expose] public section

/-!
# Products and differences of corrected restrictions

Two corrections of the same element differ by an induced coefficient
unit. Conjugation by a corrected restriction normalizes the induced
coefficient algebra. All identities are checked before passing to the
subspace, so no extension of an arbitrary subspace operator is needed.
-/

namespace GI.Position.Batches

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]

variable {U W Z : Submodule F V} {e f : V ≃ₗ[F] V}

theorem carry_mul (he : U.map e.toLinearMap = W) (hf : W.map f.toLinearMap = Z) :
    U.map (e.trans f).toLinearMap = Z := by
  change U.map (f.toLinearMap.comp e.toLinearMap) = Z
  rw [Submodule.map_comp, he,hf]

theorem carry_inv (he : U.map e.toLinearMap = W) : W.map e.symm.toLinearMap = U := by
  rw [← he, ← Submodule.map_comp]
  have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  rw [h, Submodule.map_id]

def restrictTo (he : U.map e.toLinearMap = U) : (RowEnd F U)ˣ :=
  rowUnit (e.ofSubmodules U U he)

theorem restrict_apply (he : U.map e.toLinearMap = U) (x : U) :
    ((restrictTo he).val.unop x).val = e x.val :=
  LinearEquiv.ofSubmodules_apply e he x

theorem restrict_inverse (he : U.map e.toLinearMap = U) (x : U) :
    ((↑(restrictTo he)⁻¹ : RowEnd F U).unop x).val = e.symm x.val := by
  apply e.injective
  rw [← restrict_apply he, ← row_mul, Units.inv_mul, row_one, LinearEquiv.apply_symm_apply]

theorem restrict_mul (he : U.map e.toLinearMap = U) (hf : U.map f.toLinearMap = U) :
    restrictTo he * restrictTo hf = restrictTo (carry_mul he hf) := by
  apply Units.ext
  apply row_ext
  intro x
  apply Subtype.ext
  rw [Units.val_mul, row_mul, restrict_apply, restrict_apply, restrict_apply, LinearEquiv.trans_apply]

theorem restrict_one (he : U.map e.toLinearMap = U) (h : e = LinearEquiv.refl F V) :
    restrictTo he = 1 := by
  apply Units.ext
  apply row_ext
  intro x
  apply Subtype.ext
  rw [restrict_apply,h]
  rfl

namespace Context

variable (D : Context F H V C) {g : H} {u v : Cˣ}
  (hu : U.map (D.move g u).toLinearMap = U) (hv : U.map (D.move g v).toLinearMap = U)

theorem restrict_diff :
    (↑(restrictTo hu)⁻¹ : RowEnd F U) * (restrictTo hv).val ∈ induced C U := by
  rw [induced_iff]
  refine ⟨(u⁻¹*v).val,fun x => ?_⟩
  rw [row_mul,restrict_apply,restrict_inverse,D.move_diff]

theorem restrict_diff_unit :
    ∃ a : (induced C U)ˣ, (restrictTo hv).val =
      (restrictTo hu).val * ((a : induced C U) : RowEnd F U) := by
  let l := (restrictTo hu)⁻¹ * restrictTo hv
  have hl : l.val ∈ induced C U := D.restrict_diff hu hv
  have hr : (↑l⁻¹ : RowEnd F U) ∈ induced C U := by
    rw [show l = _ from rfl, mul_inv_rev, inv_inv, Units.val_mul]
    exact D.restrict_diff hv hu
  refine ⟨⟨⟨l.val,hl⟩,⟨↑l⁻¹,hr⟩,Subtype.ext l.mul_inv,Subtype.ext l.inv_mul⟩,?_⟩
  change _ = (restrictTo hu).val * ((↑(restrictTo hu)⁻¹ : RowEnd F U) * (restrictTo hv).val)
  rw [← mul_assoc,Units.mul_inv,one_mul]

theorem restrict_normalizes (a : RowEnd F U) (ha : a ∈ induced C U) :
    (↑(restrictTo hu)⁻¹ : RowEnd F U) * a * (restrictTo hu).val ∈ induced C U := by
  obtain ⟨c,hc⟩ := (induced_iff C U a).mp ha
  rw [induced_iff]
  refine ⟨(↑u⁻¹ : C)*c*u.val,fun x => ?_⟩
  rw [row_mul, row_mul, restrict_apply, hc, restrict_inverse, D.move_conj]

theorem corrects [Module.Finite F C] (x : U) (h : ∃ a : (induced C U)ˣ,
    (restrictTo hu).val = ((a : induced C U) : RowEnd F U)) :
    ∃ w : Cˣ, D.move g w x.val = x.val := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨v,hv⟩ := induced_unit C U a⁻¹
  refine ⟨u*v,?_⟩
  rw [move_coeff, ← restrict_apply hu, ha, ← hv, ← row_mul]
  have he : a.val.val * (↑a⁻¹ : induced C U).val = 1 := congrArg Subtype.val a.mul_inv
  rw [he,row_one]

end Context
end GI.Position.Batches
