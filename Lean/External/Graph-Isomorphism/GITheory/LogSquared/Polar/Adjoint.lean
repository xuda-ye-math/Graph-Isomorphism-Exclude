module

public import GITheory.LogSquared.Polar.Ambient
public import GITheory.Group.Classical.Forms

@[expose] public section

/-!
# Pairing identities in the two isotropic summands
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]

open GI.ClassicalGroup

theorem switch (hs : Function.Involutive σ) (x y : Vec F k) :
    σ (pairing σ y x) = pairing σ x y := by
  simp only [pairing,dotProduct,Function.comp_apply,map_sum,map_mul,hs _]
  apply Finset.sum_congr rfl
  exact fun _ _ => mul_comm _ _

theorem left_add (x y z : Vec F k) :
    pairing σ (x+y) z = pairing σ x z + pairing σ y z := by
  have he : σ ∘ (x+y) = σ ∘ x + σ ∘ y := funext fun _ => map_add σ _ _
  rw [pairing,he,add_dotProduct]
  rfl

theorem right_add (x y z : Vec F k) :
    pairing σ x (y+z) = pairing σ x y + pairing σ x z := dotProduct_add _ _ _

theorem adj_pair (X : Square F k) (x y : Vec F k) :
    pairing σ (X *ᵥ x) y = pairing σ x (adj σ X *ᵥ y) := by
  have he : σ ∘ (X *ᵥ x) = X.map σ *ᵥ (σ ∘ x) :=
    funext (σ.toRingHom.map_mulVec X x)
  rw [pairing,he,pairing,dotProduct_mulVec,adj,transpose_map,vecMul_transpose]

theorem adj_fold (hs : Function.Involutive σ) (X : Square F k) :
    adj σ (fold σ (-1) X) = -fold σ (-1) X := by
  have he : fold σ (-1) X = X - adj σ X := by
    change X + (-1:F) • adj σ X = _
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he,adj_sub,adj_twice σ hs,neg_sub]

theorem skew_pair (hs : Function.Involutive σ) (X : Square F k) (x y : Vec F k) :
    pairing σ (fold σ (-1) X *ᵥ x) y = -pairing σ x (fold σ (-1) X *ᵥ y) := by
  rw [adj_pair,adj_fold σ hs,neg_mulVec,pairing,pairing,dotProduct_neg]

end GI.LogSquared.Polar
