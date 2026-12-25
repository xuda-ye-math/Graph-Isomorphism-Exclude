module

public import GITheory.Group.Unitary.Large

@[expose] public section

/-!
# Restricting to the fixed field in one hyperbolic plane

Rescale the second coordinate by a nonzero skew scalar. The
alternating determinant over the fixed field then supplies a
faithful SL₂ action by unitary transformations.
-/

namespace GI.Hermitian

open Matrix ClassicalGroup
open scoped MatrixGroups
variable {F Z : Type*} [Field F] [StarRing F] [AddCommGroup Z] [Module F Z]

def extend (F : Type*) [Field F] [StarRing F] : SL(2,fixed F) →* SL(2,F) :=
  SpecialLinearGroup.map (fixed F).subtype

theorem extend_injective : Function.Injective (extend F) := by
  intro g h he
  apply SpecialLinearGroup.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun a : SL(2,F) => a.val i j) he

def action (Z : Type*) [AddCommGroup Z] [Module F Z] :
    SL(2,fixed F) →* (((F × F) × Z) ≃ₗ[F] ((F × F) × Z)) :=
  MonoidHom.mk' (fun g => (Symplectic.restrict (extend F g)).prodCongr
    (LinearEquiv.refl F Z)) (by
      intro g h
      apply LinearEquiv.ext
      intro x
      apply Prod.ext
      · change Symplectic.column (extend F (g*h)) x.1 = _
        rw [map_mul,Symplectic.column_mul]
        rfl
      · rfl)

theorem action_apply (g : SL(2,fixed F)) (x : (F × F) × Z) :
    action Z g x = (Symplectic.column (extend F g) x.1,x.2) := rfl

theorem action_injective : Function.Injective (action (F := F) Z) := by
  intro g h he
  apply extend_injective
  apply Symplectic.injective (LinearMap.id : F →ₗ[F] F)
  apply Symplectic.ext
  intro x
  exact congrArg (fun e : ((F × F) × Z) ≃ₗ[F] ((F × F) × Z) => (e (x,0)).1) he

def conj (x : F × F) := (star x.1,star x.2)

theorem column_conj (g : SL(2,fixed F)) (x : F × F) :
    conj (Symplectic.column (extend F g) x) =
      Symplectic.column (extend F g) (conj x) := by
  have hf (i j : Fin 2) : star ((extend F g).val i j) = (extend F g).val i j :=
    fixed_star (g.val i j)
  simp [conj,Symplectic.column,hf,mul_comm]

noncomputable def reshape (δ : Fˣ) : ((F × F) × Z) ≃ₗ[F] Space Unit F Z :=
  let l := (LinearEquiv.funUnique Unit F F).symm
  let r := (LinearEquiv.smulOfUnit (M := F) δ).trans l
  (((l.prodCongr r).prodCongr (LinearEquiv.refl F Z))).trans (LinearEquiv.prodAssoc _ _ _ _)

theorem reshape_pair (δ : Fˣ) (hs : star (δ : F) = -δ.val) (B : Z → Z → F)
    (x y : (F × F) × Z) :
    hermitian starRingAut B (reshape δ x) (reshape δ y) =
      -δ.val * Symplectic.pair (LinearMap.id : F →ₗ[F] F) (conj x.1) y.1 + B x.2 y.2 := by
  simp only [hermitian,pairing,dotProduct,Fintype.sum_unique,Function.comp_apply,
    starRingAut_apply,star_mul,star_star]
  change star x.1.1 * (δ.val * y.1.2) + star (δ.val * x.1.2) * y.1.1 + B x.2 y.2 = _
  rw [star_mul,hs]
  simp only [Symplectic.pair,conj,LinearMap.id_apply]
  ring

theorem reshape_preserve (δ : Fˣ) (hs : star (δ : F) = -δ.val) (B : Z → Z → F)
    (g : SL(2,fixed F)) (x y : (F × F) × Z) :
    hermitian starRingAut B (reshape δ (action Z g x)) (reshape δ (action Z g y)) =
      hermitian starRingAut B (reshape δ x) (reshape δ y) := by
  rw [reshape_pair δ hs,reshape_pair δ hs]
  simp only [action_apply,column_conj,Symplectic.column_pair]

end GI.Hermitian
