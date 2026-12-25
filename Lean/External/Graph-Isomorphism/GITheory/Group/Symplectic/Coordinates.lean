module

public import GITheory.Group.Symplectic.Plane
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

/-!
# Dual coordinates on the extension plane

The second coordinate is expressed in the dual basis for
`(a,b) ↦ ℓ (ab)`. This identifies the symplectic form with the
standard block matrix over the base field.
-/

namespace GI.Symplectic

open Matrix
variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι]
variable (b : Module.Basis ι F E) (ℓ : E →ₗ[F] F)

noncomputable def dual : E →ₗ[F] (ι → F) where
  toFun y i := ℓ (b i * y)
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp

theorem dot_dual (x y : E) : b.equivFun x ⬝ᵥ dual b ℓ y = ℓ (x*y) := by
  conv_rhs => rw [← b.sum_equivFun x,Finset.sum_mul,map_sum]
  simp [dotProduct,dual]

theorem dual_injective (hl : ℓ 1 = 1) : Function.Injective (dual b ℓ) := by
  intro x y he
  by_contra hne
  have hn : x-y ≠ 0 := sub_ne_zero.mpr hne
  have ht : dual b ℓ (x-y) = 0 := by rw [map_sub,he,sub_self]
  have hf := dot_dual b ℓ (x-y)⁻¹ (x-y)
  rw [ht,dotProduct_zero,inv_mul_cancel₀ hn,hl] at hf
  exact zero_ne_one hf

variable [Finite E] {ℓ} (hl : ℓ 1 = 1)

noncomputable def dualEquiv : E ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofBijective (dual b ℓ) ⟨dual_injective b ℓ hl, by
    intro y
    have hs := Finite.surjective_of_injective
      (b.equivFun.symm.injective.comp (dual_injective b ℓ hl))
    obtain ⟨x,hx⟩ := hs (b.equivFun.symm y)
    exact ⟨x,b.equivFun.symm.injective hx⟩⟩

noncomputable def coords : (E × E) ≃ₗ[F] ((ι ⊕ ι) → F) :=
  (b.equivFun.prodCongr (dualEquiv b hl)).trans
    (LinearEquiv.sumArrowLequivProdArrow ι ι F F).symm

theorem coords_left (x : E × E) (i : ι) :
    coords b hl x (.inl i) = b.equivFun x.1 i := rfl

theorem coords_right (x : E × E) (i : ι) :
    coords b hl x (.inr i) = dual b ℓ x.2 i := rfl

variable [DecidableEq ι]

theorem standard (x y : E × E) :
    coords b hl x ⬝ᵥ (J ι F *ᵥ coords b hl y) = pair ℓ x y := by
  rw [J,fromBlocks_mulVec,zero_mulVec,zero_mulVec,neg_mulVec,one_mulVec,one_mulVec,
    zero_add,add_zero,dotProduct,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply,coords_left,
    coords_right,mul_neg,Finset.sum_neg_distrib]
  change -(b.equivFun x.1 ⬝ᵥ dual b ℓ y.2) + dual b ℓ x.2 ⬝ᵥ b.equivFun y.1 = _
  rw [dot_dual,dotProduct_comm,dot_dual,pair,map_sub,mul_comm y.1,sub_eq_neg_add]

end GI.Symplectic
