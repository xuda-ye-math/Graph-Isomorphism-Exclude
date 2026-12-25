module

public import GITheory.LogSquared.Classical.Factors
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Composing a quotient with maps on its factors

The first map extends a small implementing module into a full one.
The second map is nonzero only on some vectors. Surjectivity of the
quotient suffices to prevent the composite from vanishing.
-/

namespace GI.LogSquared.Classical.Twist.Data
open TensorProduct Module

variable {K X Y V W D : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D]

theorem pure_ne_zero {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[K] w ≠ 0 := by
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one K hv
  intro h
  have eq := congrArg (fun z => (TensorProduct.lid K W) (TensorProduct.map f LinearMap.id z)) h
  simp only [TensorProduct.map_tmul,hf,LinearMap.id_apply,lid_tmul,one_smul,map_zero] at eq
  exact hw eq

variable (P : X →ₗ[K] V ⊗[K] Y) (T : V →ₗ[K] W) (L : Y →ₗ[K] D)

noncomputable def composeStep : X →ₗ[K] W ⊗[K] D := (TensorProduct.map T L).comp P

theorem step_nonzero [Nontrivial V] (hp : Function.Surjective P) (ht : Function.Injective T)
    (hl : L ≠ 0) : composeStep P T L ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hp (v ⊗ₜ[K] y)
  intro h
  apply pure_ne_zero (K := K) (fun he => hv (ht (he.trans (map_zero T).symm) : v = 0) :
    T v ≠ 0) hy
  rw [← TensorProduct.map_tmul,← hx]
  exact DFunLike.congr_fun h x

theorem step_equivariant (a : X ≃ₗ[K] X) (b : V ≃ₗ[K] V) (c : Y ≃ₗ[K] Y)
    (d : W ≃ₗ[K] W) (e : D ≃ₗ[K] D)
    (hp : ∀ x, P (a x) = TensorProduct.congr b c (P x))
    (ht : ∀ v, T (b v) = d (T v)) (hl : ∀ y, L (c y) = e (L y)) (x : X) :
    composeStep P T L (a x) = TensorProduct.congr d e (composeStep P T L x) := by
  simp only [composeStep,LinearMap.comp_apply,hp]
  induction P x with
  | tmul v y => rw [congr_tmul,TensorProduct.map_tmul,ht,hl,TensorProduct.map_tmul,congr_tmul]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end GI.LogSquared.Classical.Twist.Data
