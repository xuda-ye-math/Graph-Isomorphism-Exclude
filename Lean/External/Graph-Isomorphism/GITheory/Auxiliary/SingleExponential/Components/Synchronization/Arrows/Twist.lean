module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Centers

@[expose] public section

/-!
# Kronecker factorization of a semilinear map normalizing the left matrix factor
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

section SemilinearTwist

variable {E₁ E₂ : Type*} [Field E₁] [Field E₂] {q d : ℕ}

theorem kronMap_matrix_ext {A₁ A₂ : Matrix (Fin q) (Fin q) E₁} {δ₁ δ₂ : Matrix (Fin d) (Fin d) E₁}
    (h : kronMap A₁ δ₁ = kronMap A₂ δ₂) : A₁ ⊗ₖ δ₁ = A₂ ⊗ₖ δ₂ := by
  ext ⟨r, x⟩ ⟨s, y⟩
  have h2 := congrFun (LinearMap.congr_fun h (Pi.single (r, x) 1)) (s, y)
  rw [kronMap_single, kronMap_single] at h2
  simpa [Matrix.kroneckerMap_apply] using h2

/-- A semilinear bijection of `Fin q × Fin d → E` that intertwines the left matrix actions
through a ring isomorphism of matrix algebras compatible with the field motion is, after
removing the field motion, a Kronecker product. -/
theorem semilinear_kron_factor (hq : 0 < q) (σ : E₁ ≃+* E₂)
    (Φ : SemilinearEquiv σ (Fin q × Fin d → E₁) (Fin q × Fin d → E₂))
    (β : Matrix (Fin q) (Fin q) E₂ ≃+* Matrix (Fin q) (Fin q) E₁)
    (hβ : ∀ r : E₂, β (algebraMap E₂ (Matrix (Fin q) (Fin q) E₂) r) =
      algebraMap E₁ (Matrix (Fin q) (Fin q) E₁) (σ.symm r))
    (hΦ : ∀ A w, Φ (kronMap (β A) 1 w) = kronMap A 1 (Φ w)) :
    ∃ (T : (Matrix (Fin q) (Fin q) E₂)ˣ) (δ : (Matrix (Fin d) (Fin d) E₂)ˣ),
      ∀ w : Fin q × Fin d → E₁, Φ w = (σ ∘ w) ᵥ* (T.val ⊗ₖ δ.val) := by
  let ψ : (Fin q × Fin d → E₂) ≃ₗ[E₂] (Fin q × Fin d → E₂) := {
    toFun := fun w => Φ (σ.symm ∘ w)
    invFun := fun w => σ ∘ (Φ.symm w)
    left_inv := fun w => by
      funext i
      change σ (Φ.symm (Φ (σ.symm ∘ w)) i) = w i
      rw [Φ.symm_apply_apply]
      exact σ.apply_symm_apply (w i)
    right_inv := fun w => by
      change Φ (σ.symm ∘ (σ ∘ Φ.symm w)) = w
      have hcomp : σ.symm ∘ (σ ∘ Φ.symm w) = Φ.symm w :=
        funext fun i => σ.symm_apply_apply _
      rw [hcomp, Φ.apply_symm_apply]
    map_add' := fun w₁ w₂ => by
      have hcomp : σ.symm ∘ (w₁ + w₂) = σ.symm ∘ w₁ + σ.symm ∘ w₂ :=
        funext fun i => map_add σ.symm (w₁ i) (w₂ i)
      change Φ (σ.symm ∘ (w₁ + w₂)) = Φ (σ.symm ∘ w₁) + Φ (σ.symm ∘ w₂)
      rw [hcomp, Φ.map_add]
    map_smul' := fun r w => by
      have hcomp : σ.symm ∘ (r • w) = σ.symm r • (σ.symm ∘ w) :=
        funext fun i => map_mul σ.symm r (w i)
      change Φ (σ.symm ∘ (r • w)) = r • Φ (σ.symm ∘ w)
      rw [hcomp, Φ.map_smul, σ.apply_symm_apply] }
  let αRing : Matrix (Fin q) (Fin q) E₂ ≃+* Matrix (Fin q) (Fin q) E₂ :=
    β.trans σ.mapMatrix
  have hα_comm : ∀ r : E₂,
      αRing (algebraMap E₂ _ r) = algebraMap E₂ _ r := by
    intro r
    change σ.mapMatrix (β (algebraMap E₂ _ r)) = _
    rw [hβ]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [RingEquiv.mapMatrix_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.one_apply_eq]
    · simp [RingEquiv.mapMatrix_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.one_apply_ne hij]
  let α : Matrix (Fin q) (Fin q) E₂ ≃ₐ[E₂] Matrix (Fin q) (Fin q) E₂ :=
    AlgEquiv.ofRingEquiv (f := αRing) hα_comm
  have hconj : ∀ A w, ψ (kronMap (α A) 1 w) = kronMap A 1 (ψ w) := by
    intro A w
    have hαA : α A = (β A).map σ := rfl
    have hpre : σ.symm ∘ (kronMap (α A) 1 w) = kronMap (β A) 1 (σ.symm ∘ w) := by
      funext ⟨s, y⟩
      simp only [Function.comp_apply, kronMap_apply, Matrix.vecMul, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, hαA, Matrix.map_apply]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, map_mul, σ.symm_apply_apply]
      by_cases hxy : x = y
      · subst hxy; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hxy]
    change Φ (σ.symm ∘ (kronMap (α A) 1 w)) = kronMap A 1 (Φ (σ.symm ∘ w))
    rw [hpre]
    exact hΦ A _
  obtain ⟨T, δ, hψ⟩ := normalizer_kronLeft hq ψ α hconj
  refine ⟨T, δ, fun w => ?_⟩
  have hv := LinearMap.congr_fun hψ (σ ∘ w)
  have hcomp : σ.symm ∘ (σ ∘ w) = w := funext fun i => σ.symm_apply_apply _
  have hlhs : ψ (σ ∘ w) = Φ w := by
    change Φ (σ.symm ∘ (σ ∘ w)) = _
    rw [hcomp]
  exact hlhs.symm.trans hv

/-- Twisting by a field motion and multiplying by a Kronecker product of two invertible
matrices is a bijection. -/
theorem semilinear_kron_bijective (σ : E₁ ≃+* E₂)
    (A : (Matrix (Fin q) (Fin q) E₂)ˣ) (D : (Matrix (Fin d) (Fin d) E₂)ˣ) :
    Function.Bijective
      (fun w : Fin q × Fin d → E₁ => (σ ∘ w) ᵥ* (A.val ⊗ₖ D.val)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun w => σ.symm ∘ (w ᵥ* ((A⁻¹).val ⊗ₖ (D⁻¹).val)), fun w => ?_, fun w => ?_⟩
  · change σ.symm ∘ (((σ ∘ w) ᵥ* (A.val ⊗ₖ D.val)) ᵥ* ((A⁻¹).val ⊗ₖ (D⁻¹).val)) = w
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, mul_inv_cancel, Units.val_one, Units.val_one, Matrix.one_kronecker_one,
      Matrix.vecMul_one]
    exact funext fun i => σ.symm_apply_apply (w i)
  · change (σ ∘ (σ.symm ∘ (w ᵥ* ((A⁻¹).val ⊗ₖ (D⁻¹).val)))) ᵥ* (A.val ⊗ₖ D.val) = w
    have hcomp : σ ∘ (σ.symm ∘ (w ᵥ* ((A⁻¹).val ⊗ₖ (D⁻¹).val))) =
        w ᵥ* ((A⁻¹).val ⊗ₖ (D⁻¹).val) :=
      funext fun i => σ.apply_symm_apply _
    rw [hcomp, Matrix.vecMul_vecMul, ← Matrix.mul_kronecker_mul, ← Units.val_mul,
      ← Units.val_mul, inv_mul_cancel, inv_mul_cancel, Units.val_one, Units.val_one,
      Matrix.one_kronecker_one, Matrix.vecMul_one]

/-- Distributivity of `vecMul` by a Kronecker product across a field isomorphism, with the
identity on the right factor. -/
theorem vecMul_map_kron_one (f : E₁ ≃+* E₂) (w : Fin q × Fin d → E₁)
    (A : Matrix (Fin q) (Fin q) E₁) (T : Matrix (Fin q) (Fin q) E₂)
    (D : Matrix (Fin d) (Fin d) E₂) :
    (f ∘ (w ᵥ* (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) E₁)))) ᵥ* (T ⊗ₖ D) =
      (f ∘ w) ᵥ* ((A.map f * T) ⊗ₖ D) := by
  have h1map : (1 : Matrix (Fin d) (Fin d) E₁).map f = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hk : f ∘ (w ᵥ* (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) E₁))) =
      (f ∘ w) ᵥ* (A.map f ⊗ₖ (1 : Matrix (Fin d) (Fin d) E₁).map f) := by
    ext ⟨s, y⟩
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.map_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul]
  rw [hk, h1map, Matrix.vecMul_vecMul, ← Matrix.mul_kronecker_mul, one_mul]

end SemilinearTwist

end GI.Auxiliary.SingleExponential.Components.Synchronization
