module

public import GITheory.LogSquared.Classical.Induce
public import GITheory.LogSquared.Classical.Permuted
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

/-!
# Squaring a separating family

Evaluate a tensor at all pairs of labels. The finite product comparison
is an equivalence. Tensoring a left inverse gives a left inverse before
that comparison, independently of equivariance.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (F : I → V →ₗ[K] W)

noncomputable def squareFamily (i : I × I) : V ⊗[K] V →ₗ[K] W ⊗[K] W :=
  TensorProduct.map (F i.1) (F i.2)

theorem square_injective (f : V →ₗ[K] W) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h : Function.LeftInverse (TensorProduct.map g g) (TensorProduct.map f f) := by
    intro u
    change ((TensorProduct.map g g).comp (TensorProduct.map f f)) u = u
    rw [← TensorProduct.map_comp,hg,TensorProduct.map_id]
    rfl
  exact h.injective

theorem square_separates [Fintype I] (hf : Function.Injective (LinearMap.pi F)) :
    Function.Injective (LinearMap.pi (squareFamily F)) := by
  classical
  let L := TensorProduct.piLeft K (I → W) (fun _ : I => W)
  let R := TensorProduct.piRight K K W (fun _ : I => W)
  have ev (u : V ⊗[K] V) (i : I) :
      R (L (TensorProduct.map (LinearMap.pi F) (LinearMap.pi F) u) i) =
        fun k => squareFamily F (i,k) u := by
    induction u with
    | tmul x y =>
      funext k
      rw [TensorProduct.map_tmul,squareFamily,TensorProduct.map_tmul]
      rfl
    | add u v hu hv =>
      rw [map_add,map_add,Pi.add_apply,map_add,hu,hv]
      funext k
      exact (map_add _ _ _).symm
  intro u v h
  apply square_injective _ hf
  apply L.injective
  funext i
  apply R.injective
  rw [ev u i,ev v i]
  funext k
  exact congrFun h (i,k)

variable {G : Type*} [Group G] [MulAction G I] (ρ : G →* (V ≃ₗ[K] V))
    (σ : G →* (W ≃ₗ[K] W))

theorem square_equivariant (hf : ∀ g i x, F (g • i) (ρ g x) = σ g (F i x))
    (g : G) (i : I × I) (x : V ⊗[K] V) :
    squareFamily F (g • i) (squareAction ρ g x) = squareAction σ g (squareFamily F i x) := by
  induction x with
  | tmul x y =>
    change TensorProduct.map (F (g • i.1)) (F (g • i.2)) (TensorProduct.congr (ρ g) (ρ g)
      (x ⊗ₜ[K] y)) = TensorProduct.congr (σ g) (σ g) (TensorProduct.map _ _ _)
    rw [congr_tmul,TensorProduct.map_tmul,hf,hf,TensorProduct.map_tmul,congr_tmul]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end GI.LogSquared.Classical.Twist.Data
