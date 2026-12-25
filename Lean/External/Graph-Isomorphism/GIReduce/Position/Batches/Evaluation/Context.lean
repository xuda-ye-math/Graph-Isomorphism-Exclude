module

public import GIReduce.Position.Batches.Evaluation.Endomorphism
public import GITheory.Position.Batches.Maps

@[expose] public section

/-!
# The mixed context of an evaluation problem

If two chosen lifts commute on the original module, their conjugations
commute on endomorphisms. Pulling back functions by inverse actions
preserves this commutation relation.
-/

noncomputable section

namespace GI.Position.Batches.Evaluation

open GI.FiniteAlgebra Module MulOpposite

variable {k H R U : Type*} [Field k] [Group H]
    [AddCommGroup R] [Module k R] [AddCommGroup U] [Module k U]

def context (σ : LinearRight k H R) : Context k H (R →ₗ[k] U) (Coefficients k U) where
  action := action σ
  one := (linear σ).act_one
  commutes := commutes σ

theorem action_commutes (σ : LinearRight k H R) {g h : H}
    (hc : ∀ b, σ.act g (σ.act h b) = σ.act h (σ.act g b)) (z : R →ₗ[k] U) :
    (action σ).act g ((action σ).act h z) = (action σ).act h ((action σ).act g z) := by
  apply LinearMap.ext
  intro b
  rw [apply_action,apply_action,apply_action,apply_action]
  apply congrArg z
  rw [← σ.act_mul,← σ.act_mul,← mul_inv_rev,← mul_inv_rev]
  apply (σ.bijective (h*g)).1
  calc
    _ = b := σ.vectors.inv_act b (h*g)
    _ = σ.act (g*h) (σ.act (g*h)⁻¹ b) := (σ.vectors.inv_act b (g*h)).symm
    _ = _ := by rw [σ.act_mul,σ.act_mul,hc]

variable {E : Type*} [Field E] [Algebra k E] [Module E U] [IsScalarTower k E U]

theorem conjugation_commutes (ρ : ProjectiveRight E H U) {g h : H}
    (hc : ∀ x, ρ.act g (ρ.act h x) = ρ.act h (ρ.act g x)) (b : End E U) :
    (conjugation k ρ).act g ((conjugation k ρ).act h b) =
      (conjugation k ρ).act h ((conjugation k ρ).act g b) := by
  have e : (ρ.act h).trans (ρ.act g) = (ρ.act g).trans (ρ.act h) :=
    LinearEquiv.ext hc
  change (ρ.act g).conj ((ρ.act h).conj b) = (ρ.act h).conj ((ρ.act g).conj b)
  exact congrArg (fun f : U ≃ₗ[E] U => f.conj b) e

theorem end_commutes (ρ : ProjectiveRight E H U) {g h : H}
    (hc : ∀ x, ρ.act g (ρ.act h x) = ρ.act h (ρ.act g x))
    (z : End E U →ₗ[k] U) :
    (action (conjugation k ρ)).act g ((action (conjugation k ρ)).act h z) =
      (action (conjugation k ρ)).act h ((action (conjugation k ρ)).act g z) :=
  action_commutes (conjugation k ρ) (conjugation_commutes ρ hc) z

end GI.Position.Batches.Evaluation

