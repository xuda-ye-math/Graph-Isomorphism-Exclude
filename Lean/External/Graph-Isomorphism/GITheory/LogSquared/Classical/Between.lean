module

public import GITheory.LogSquared.Classical.Minimal
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Intertwiners between two realizations

Averaging on Hom cancels the two copies of the multiplier. Translating
the input by the first action before averaging, and undoing it afterwards,
recovers the original map up to the order of the index group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module

variable {U Z K V W : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))

def homAction (w : U) : (V →ₗ[K] W) ≃ₗ[K] (V →ₗ[K] W) :=
  (A w).arrowCongr (B w)

theorem hom_mul (ha : D.Acts A) (hb : D.Acts B) (u w : U) (T : V →ₗ[K] W) :
    homAction A B u (homAction A B w T) = homAction A B (u+w) T := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (A u).surjective x
  obtain ⟨v,rfl⟩ := (A w).surjective y
  simp only [homAction,LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply]
  rw [hb,ha,map_smul,LinearEquiv.symm_apply_apply,map_smul,map_smul]

theorem hom_zero (ha : D.Acts A) (hb : D.Acts B) (T : V →ₗ[K] W) :
    homAction A B 0 T = T := by
  apply (homAction A B 0).injective
  rw [D.hom_mul A B ha hb,zero_add]

variable [Fintype U]

def average (T : V →ₗ[K] W) : V →ₗ[K] W := ∑ w, homAction A B w T

theorem intertwines (ha : D.Acts A) (hb : D.Acts B) (T : V →ₗ[K] W) (u : U) (x : V) :
    average A B T (A u x) = B u (average A B T x) := by
  have he : homAction A B u (average A B T) = average A B T := by
    unfold average
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.addLeft u) _ _ fun w => D.hom_mul A B ha hb u w T
  have h := DFunLike.congr_fun he (A u x)
  rw [homAction,LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype U] in
theorem translated (ha : D.Acts A) (T : V →ₗ[K] W) (z w : U) (x : V) :
    homAction A B w (T.comp (A z).toLinearMap) ((A z).symm x) =
      D.weight z w • homAction A B w T x := by
  obtain ⟨y,rfl⟩ := (A w).surjective x
  have he : A z ((A w).symm ((A z).symm (A w y))) = D.weight z w • y := by
    apply (A w).injective
    rw [D.commutes A ha,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,map_smul]
  simp only [homAction,LinearEquiv.arrowCongr_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,he,map_smul]

theorem recover (ha : D.Acts A) (hb : D.Acts B) (T : V →ₗ[K] W) (x : V) :
    ∑ z : U, average A B (T.comp (A z).toLinearMap) ((A z).symm x) =
      (Fintype.card U : K) • T x := by
  simp only [average,LinearMap.sum_apply,D.translated A B ha]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · simp [weight_zero,D.hom_zero A B ha hb]
  · intro w _ hw
    rw [D.weight_sum _ hw,zero_smul]

end GI.LogSquared.Classical.Twist.Data
