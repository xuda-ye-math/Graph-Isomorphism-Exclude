module

public import GITheory.LogSquared.Classical.MultiplicityAction
public import GITheory.LogSquared.Classical.SimpleQuotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

/-!
# Equivariant descent from a character space

The multiplicity action need not be semisimple. Pass to any simple
quotient and tensor the projection with the identity of the first
factor. The resulting map is onto and the dimension charge is exact
before this final projection.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U Z K V W G : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G]

theorem project_tensor (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))
    (S : Submodule K W) (hs : Invariant σ S) (g : G) (u : V ⊗[K] W) :
    TensorProduct.map LinearMap.id S.mkQ (TensorProduct.congr (ρ g) (σ g) u) =
      TensorProduct.congr (ρ g) (onQuotient σ S hs g)
        (TensorProduct.map LinearMap.id S.mkQ u) := by
  induction u with
  | tmul v w =>
    rw [TensorProduct.congr_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      TensorProduct.congr_tmul]
    rfl
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

variable [IsAlgClosed K] [Fintype U] [FiniteDimensional K V] [Nontrivial V]
    [FiniteDimensional K W] [Nontrivial W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))
    (ha : D.Acts A) (hs : Simple A) (hc : (Fintype.card U : K) ≠ 0) (hb : D.Acts B)
    (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))
    (π : G → (U ≃+ U)) (hr : ∀ g, Implements A (π g) (ρ g))
    (ht : ∀ g, Implements B (π g) (σ g))

include ha hs hc hb hr ht

theorem descend :
    ∃ (S : Submodule K (copies A B)) (τ : G →* ((copies A B ⧸ S) ≃ₗ[K] (copies A B ⧸ S)))
      (P : W →ₗ[K] V ⊗[K] (copies A B ⧸ S)),
      Nontrivial (copies A B ⧸ S) ∧ Simple (fun g => τ g) ∧ Function.Surjective P ∧
      (∀ g x, P (σ g x) = TensorProduct.congr (ρ g) (τ g) (P x)) ∧
      finrank K V * finrank K (copies A B ⧸ S) ≤ finrank K W := by
  let E := D.evaluation A B ha hs hc hb
  let μ := multiplicityAction A B ρ σ π hr ht
  have hn : Nontrivial (copies A B) := by
    obtain ⟨T,hT,hi⟩ := D.between A B ha hb hc
    exact Submodule.nontrivial_iff_ne_bot.mpr (fun h =>
      hT (show T ∈ (⊥ : Submodule K (V →ₗ[K] W)) from h ▸ (show T ∈ copies A B from hi)))
  obtain ⟨S,hS,hp,hm⟩ := maximal μ
  let P := (TensorProduct.map (LinearMap.id : End K V) S.mkQ).comp E.symm.toLinearMap
  have onto : Function.Surjective P :=
    (LinearMap.lTensor_surjective V S.mkQ_surjective).comp E.symm.surjective
  refine ⟨S,onQuotient μ S hS,P,quotient_nontrivial _ hp,quotient_simple μ S hS hm,onto,?_,?_⟩
  · intro g x
    obtain ⟨u,rfl⟩ := E.surjective x
    have h : E (TensorProduct.congr (ρ g) (μ g) u) = σ g (E u) :=
      evaluation_equivariant A B ρ σ π hr ht g u
    simp only [P,LinearMap.comp_apply,LinearEquiv.coe_coe,← h,LinearEquiv.symm_apply_apply]
    exact project_tensor ρ μ S hS g u
  · have h := LinearMap.finrank_le_finrank_of_surjective onto
    rwa [Module.finrank_tensorProduct] at h

end GI.LogSquared.Classical.Twist.Data
