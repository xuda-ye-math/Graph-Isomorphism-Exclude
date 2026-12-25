module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Operators

@[expose] public section

/-!
# Realizing adjusted operators by allowed elements of the ambient ring

Only the witnesses inhabit the full unit groups. The calculations on
each extension use the image algebra, whose units lift through the
coefficient homomorphism.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G W : Type*} [Field F] [Group G] [Ring W] [Algebra F W]
    {P R : Family F G W} {V U L : Submodule F W} (h : Components.Fixed P R V U L)
    [Finite W] {g : G}

private theorem pullUnit {A M : Type*} [Ring A] [Algebra F A] [Finite A]
    [AddCommGroup M] [Module F M] [Finite M]
    (π : A →ₐ[F] RowEnd F M) (v : (RowEnd F M)ˣ) (hv : v.val ∈ π.range) :
    ∃ u : Aˣ, π u.val = v.val := by
  let _ := row_finite F M
  obtain ⟨u,hu⟩ := units_surjective F (A := A) (B := ↥π.range)
    π.rangeRestrict.toRingHom π.rangeRestrict_surjective (restrictUnit _ v hv)
  exact ⟨u,congrArg Subtype.val hu⟩

theorem right_witness (t : (RowEnd F U)ˣ) (ht : (first h).allows g t) :
    ∃ p : Wˣ, P.allows g p ∧ ∀ x : U, (push x t).val = x.val * p.val := by
  simp only [Family.allows,first] at ht
  obtain ⟨a,eq⟩ := pullUnit (F := F) (A := ↥P.coeff) (M := ↥U)
    h.rightAct (t*(right h g)⁻¹) ht
  let p : Wˣ := Units.map P.coeff.val.toMonoidHom a
  refine ⟨p * P.lift g,P.correct (a := p) a.val.property g,fun x => ?_⟩
  have e : push x t = push (push x (t*(right h g)⁻¹)) (right h g) := by
    rw [push_mul,inv_push]
  rw [e,right_apply,Units.val_mul,← mul_assoc]
  exact congrArg (· * (P.lift g).val) (congrArg (fun z : RowEnd F U => (z.unop x).val) eq.symm)

theorem left_witness (t : (RowEnd F L)ˣ) (ht : (second h).allows g t) :
    ∃ r : Wˣ, R.allows g r ∧ ∀ x : L, (push x t).val = (r⁻¹).val * x.val := by
  simp only [Family.allows,second] at ht
  let _ : Finite R.coeffᵐᵒᵖ := Finite.of_injective unop unop_injective
  obtain ⟨a,eq⟩ := pullUnit (F := F) (A := R.coeffᵐᵒᵖ) (M := ↥L)
    h.leftAct (t*(left h g)⁻¹) ht
  let b : R.coeffˣ := (Units.opEquiv a).unop
  let r : Wˣ := Units.map R.coeff.val.toMonoidHom b
  refine ⟨r⁻¹ * R.lift g,R.correct (inverse_mem R.coeff (t := r) b.val.property) g,fun x => ?_⟩
  have e : push x t = push (push x (t*(left h g)⁻¹)) (left h g) := by
    rw [push_mul,inv_push]
  rw [e,left_apply,mul_inv_rev,inv_inv,Units.val_mul,mul_assoc]
  exact congrArg (((R.lift g)⁻¹).val * ·) (congrArg (fun z : RowEnd F L => (z.unop x).val) eq.symm)

end GI.Auxiliary.SingleExponential.Rectangle
