module

public import GITheory.LogSquared.Classical.FixedFamily
public import GITheory.LogSquared.Classical.Dual

@[expose] public section

/-!
# Projective variance on the dual of the fourth tensor power

The chosen right lifts need not be normalized. Their scalar factors
square on a tensor square and invert on the dual.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct GI.FiniteAlgebra Natural

variable {E X G J : Type*} [Field E] [AddCommGroup X] [Module E X] [Group G] [Group J]
    (Q : ProjectiveRight E J X) (μ : G →* J) (τ : G →* (X ≃ₗ[E] X))

theorem proportional_square (A B : X ≃ₗ[E] X) (c : Eˣ) (h : ∀ x, A x = (c : E) • B x)
    (z : X ⊗[E] X) : TensorProduct.congr A A z =
      ((↑(c*c)) : E) • TensorProduct.congr B B z := by
  induction z with
  | tmul x y => rw [congr_tmul,congr_tmul,h,h,smul_tmul_smul,Units.val_mul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

noncomputable def squareRight : ProjectiveRight E J (X ⊗[E] X) where
  act g := TensorProduct.congr (Q.act g) (Q.act g)
  act_mul g h := by
    obtain ⟨c,hc⟩ := Q.act_mul g h
    refine ⟨c*c,fun z => ?_⟩
    have t := proportional_square _ (Q.act h * Q.act g) c hc z
    rw [TensorProduct.congr_mul] at t
    exact t

theorem aligned_square (ha : ∀ g, Align Q μ g (τ g)) :
    ∀ g, Align (squareRight Q) μ g (squareAction τ g) := by
  intro g
  obtain ⟨c,hc⟩ := ha g
  exact ⟨c*c,proportional_square _ (τ g) c hc⟩

theorem aligned_contra (ha : ∀ g, Align Q μ g (τ g)) :
    Lifts (dualAction Q) μ (contra τ) := by
  intro g f
  obtain ⟨c,hc⟩ := ha g
  change (E ∙ f).map ((dualAction Q).act (μ g)⁻¹).toLinearMap = _
  rw [Submodule.map_span,Set.image_singleton]
  symm
  apply Submodule.span_singleton_eq_span_singleton.mpr
  refine ⟨c⁻¹,?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (Q.act (μ g)⁻¹).surjective x
  change (↑(c⁻¹) : E) • f (τ g⁻¹ (Q.act (μ g)⁻¹ y)) =
    f ((Q.act (μ g)⁻¹).symm (Q.act (μ g)⁻¹ y))
  rw [LinearEquiv.symm_apply_apply,hc,map_smul,map_inv]
  change (↑(c⁻¹) : E) • f ((c : E) • (τ g).symm (τ g y)) = _
  rw [LinearEquiv.symm_apply_apply,map_smul,Units.val_inv_eq_inv_val,inv_smul_smul₀ c.ne_zero]

theorem fourth_lifts (ha : ∀ g, Align Q μ g (τ g)) :
    Lifts (dualAction (squareRight (squareRight Q))) μ (contra (squareAction (squareAction τ))) :=
  aligned_contra _ _ _ (aligned_square _ _ _ (aligned_square _ _ _ ha))

end GI.LogSquared.Classical.Twist.Data
