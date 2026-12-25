module

public import GITheory.LogSquared.Polar.Stability

@[expose] public section

/-!
# Paired coordinates with two opposite shear groups

The tail is arbitrary. The only twist used on the second half is
the field involution in the contragredient representation.
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)
variable {G : Type} [Group G]
variable {Z : Type} [AddCommGroup Z] [Module F Z]
abbrev Whole (F Z : Type) (l : ℕ) := GI.ClassicalGroup.Space (Fin l) F Z

structure Chart (F G Z : Type) [Field F] [Group G] [AddCommGroup Z] [Module F Z] (l : ℕ) where
  twist : F ≃+* F
  twice : Function.Involutive twist
  sign : F
  rep : G →* Whole F Z l ≃ₗ[F] Whole F Z l
  faithful : Function.Injective rep
  levi : SL(l,F) →* G
  up : Shears F G l
  down : Shears F G l
  diagonal : ∀ g x y z, rep (levi g) (x,y,z) =
    (g.val *ᵥ x,(mate twist g).val *ᵥ y,z)
  upper : ∀ X x y z, rep (up.act X) (x,y,z) = (x + fold twist sign X *ᵥ y,y,z)
  lower : ∀ X x y z, rep (down.act X) (x,y,z) = (x,y + fold twist sign X *ᵥ x,z)

theorem commute (hs : Function.Involutive σ) (g : SL(k,F)) (X : Square F k) :
    g.val * fold σ δ X = fold σ δ (g.val * X * adj σ g.val) * (mate σ g).val := by
  rw [fold_congr σ δ hs,Matrix.mul_assoc _ (adj σ g.val),adj_cancel,Matrix.mul_one]

namespace Chart
variable (C : Chart F G Z l)

theorem up_covariant : Covariant C.twist C.up C.levi := by
  intro g X
  apply C.faithful
  apply LinearEquiv.ext
  rintro ⟨x,y,z⟩
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,C.upper,C.diagonal,C.diagonal,C.upper,
    mulVec_add,mulVec_mulVec,mulVec_mulVec,commute _ _ C.twice]

theorem down_covariant : Covariant C.twist C.down (fun g => C.levi (mate C.twist g)) := by
  intro g X
  apply C.faithful
  apply LinearEquiv.ext
  rintro ⟨x,y,z⟩
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,C.lower,C.diagonal,C.diagonal,C.lower,
    mate_twice _ C.twice,mulVec_add,mulVec_mulVec,mulVec_mulVec,commute _ _ C.twice]

end Chart
end GI.LogSquared.Polar
