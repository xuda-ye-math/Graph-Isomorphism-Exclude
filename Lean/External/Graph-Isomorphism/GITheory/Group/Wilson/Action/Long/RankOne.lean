module

public import GITheory.Group.Wilson.Action.Roots

@[expose] public section

/-!
# Rank one for the simple long root

The two opposite long-root groups supply the second Weyl reflection
and the inverse-parameter diagonal. On the pair of coordinates
`m4, bm4`, the opposite shear at a unit `u` factors with two ordinary
shears at `u⁻¹`. The same factorization holds on the full quotient basis.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem long_rank_one_unit (τ : F ≃+* F) (u : Fˣ) :
    sigma F * long τ u * (sigma F)⁻¹ =
      long τ (u : F)⁻¹ * sigma F * torus τ u u⁻¹ * long τ (u : F)⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext i
  change swap (shear τ u (swap x)) i =
    shear τ (u : F)⁻¹ (swap (torus τ u u⁻¹ (shear τ (u : F)⁻¹ x))) i
  have h4 : (4 : F) = 0 := by
    rw [show (4 : F) = 2 + 2 by ring,CharTwo.two_eq_zero,zero_add]
  cases i <;>
    simp [swap,second,shear,torus_apply,weight,image_apply] <;>
    field_simp <;> ring_nf <;> simp [CharTwo.two_eq_zero,h4]

theorem long_rank_one (_hτ : Twist τ) (u : F) (hu : u ≠ 0) :
    ∃ a b : F, ∃ c d : Fˣ,
      sigma F * long τ u * (sigma F)⁻¹ =
        long τ a * sigma F * torus τ c d * long τ b :=
  ⟨_,_,_,_,long_rank_one_unit τ (Units.mk0 u hu)⟩

theorem long_weyl_word (τ : F ≃+* F) (u : Fˣ) :
    long τ (u : F)⁻¹ * (sigma F * long τ u * (sigma F)⁻¹) * long τ (u : F)⁻¹ =
      sigma F * torus τ u u⁻¹ := by
  have hs (v : F) : long τ v * long τ v = 1 := by
    rw [← long_add,CharTwo.add_self_eq_zero,long_zero]
  rw [long_rank_one_unit,← mul_assoc,← mul_assoc,← mul_assoc,hs,one_mul,
    mul_assoc,hs,mul_one]

private theorem long_weyl_generate (τ : F ≃+* F) (u : Fˣ) :
    sigma F * torus τ u u⁻¹ ∈ Subgroup.closure
      {g : Ambient F | (∃ v, g = long τ v) ∨ ∃ v, g = sigma F * long τ v * (sigma F)⁻¹} := by
  rw [← long_weyl_word]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.subset_closure (Or.inl ⟨_,rfl⟩))
    (Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)))
    (Subgroup.subset_closure (Or.inl ⟨_,rfl⟩))

theorem sigma_generate (_hτ : Twist τ) :
    sigma F ∈ Subgroup.closure
      {g : Ambient F | (∃ u, g = long τ u) ∨ ∃ u, g = sigma F * long τ u * (sigma F)⁻¹} := by
  have ht : torus τ 1 1 = 1 := by
    apply LinearEquiv.ext
    intro x
    funext i
    change (weight τ 1 1 i : F) * x i = x i
    cases i <;> simp [weight,image_apply]
  simpa only [inv_one,ht,mul_one] using long_weyl_generate τ 1

theorem long_diagonal_generate (hτ : Twist τ) (t : Fˣ) :
    torus τ t t⁻¹ ∈ Subgroup.closure
      {g : Ambient F | (∃ u, g = long τ u) ∨ ∃ u, g = sigma F * long τ u * (sigma F)⁻¹} := by
  simpa only [inv_mul_cancel_left] using Subgroup.mul_mem _
    (Subgroup.inv_mem _ (sigma_generate hτ)) (long_weyl_generate τ t)

end GI.Wilson
