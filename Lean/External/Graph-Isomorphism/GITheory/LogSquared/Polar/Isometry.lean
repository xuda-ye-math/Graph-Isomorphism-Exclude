module

public import GITheory.LogSquared.Polar.Adjoint

@[expose] public section

/-!
# Shears preserving the quadratic and Hermitian forms

The diagonal identity for the quadratic form uses subtraction before
evaluation, so it still holds over fields of characteristic two.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

open GI.ClassicalGroup

omit [AddCommGroup Z] [Module F Z] in
theorem hermitian_pair (hs : Function.Involutive σ) (B : Z → Z → F)
    (x y : Whole F Z l) : hermitian σ B x y =
      pairing σ x.1 y.2.1 + pairing σ x.2.1 y.1 + B x.2.2 y.2.2 := by
  rw [hermitian,switch σ hs]

theorem unitary_inside (hs : Function.Involutive σ) (B : Z → Z → F) :
    (standard σ (-1) Z l hs).Inside (unitary σ (Fin l) B) := by
  refine ⟨?_,?_,?_⟩
  · intro g x y
    change hermitian σ B (block σ Z g x) (block σ Z g y) = hermitian σ B x y
    simp only [hermitian,block_apply,pairing_block]
  · intro X x y
    let U := upperMove Z (fold σ (-1) X)
    change hermitian σ B (U x) (U y) = hermitian σ B x y
    simp only [hermitian_pair σ hs,U,upperMove,LinearEquiv.coe_mk,LinearMap.coe_mk,
      AddHom.coe_mk,left_add,right_add,skew_pair σ hs]
    abel
  intro X x y
  let U := lowerMove Z (fold σ (-1) X)
  change hermitian σ B (U x) (U y) = hermitian σ B x y
  simp only [hermitian_pair σ hs,U,lowerMove,LinearEquiv.coe_mk,LinearMap.coe_mk,
    AddHom.coe_mk,left_add,right_add,skew_pair σ hs]
  abel

theorem zero_diagonal (X : Square F l) (x : Vec F l) :
    x ⬝ᵥ (fold (RingEquiv.refl F) (-1) X *ᵥ x) = 0 := by
  have ha : (X *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (adj (RingEquiv.refl F) X *ᵥ x) :=
    adj_pair (RingEquiv.refl F) X x x
  change x ⬝ᵥ ((X + (-1 : F) • adj (RingEquiv.refl F) X) *ᵥ x) = 0
  rw [neg_one_smul,← sub_eq_add_neg,sub_mulVec,dotProduct_sub,← ha,dotProduct_comm,sub_self]

theorem orthogonal_inside (q : Z → F) :
    (standard (RingEquiv.refl F) (-1) Z l (fun _ => rfl)).Inside (orthogonal (Fin l) q) := by
  refine ⟨?_,?_,?_⟩
  · intro g
    apply (mem_orthogonal _ _).mpr
    intro x
    exact congrArg (· + q x.2.2) (pairing_block (RingEquiv.refl F) g x.1 x.2.1)
  · intro X
    apply (mem_orthogonal _ _).mpr
    intro x
    change (x.1 + fold (RingEquiv.refl F) (-1) X *ᵥ x.2.1) ⬝ᵥ x.2.1 + q x.2.2 = _
    rw [add_dotProduct,dotProduct_comm (_ *ᵥ _) x.2.1,zero_diagonal,add_zero,quadratic]
  intro X
  apply (mem_orthogonal _ _).mpr
  intro x
  change x.1 ⬝ᵥ (x.2.1 + fold (RingEquiv.refl F) (-1) X *ᵥ x.1) + q x.2.2 = _
  rw [dotProduct_add,zero_diagonal,add_zero,quadratic]

end GI.LogSquared.Polar
