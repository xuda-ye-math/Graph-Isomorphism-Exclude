module

public import GITheory.Auxiliary.SingleExponential.Central.Prescription
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Composition and inversion of prescribed block maps

The block maps of a prescription compose: the free factors multiply after the
field change, and the scalar discrepancy of the projectively specified second
factors is absorbed by the free factor. At the identity the block map is the
plain action of the free factor. An injective block map has a block map along
the inverse label as left inverse.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Batch

open GI.Auxiliary.SingleExponential.Operators GI.Auxiliary.SingleExponential.Central
open Matrix Module
open scoped Kronecker

section Kron

variable {K₁ K₂ m n m' n' : Type*} [Field K₁] [Field K₂] [Fintype m] [Fintype m']

theorem map_vecMul_kron (f : K₁ ≃+* K₂) (w : m × m' → K₁) (A : Matrix m n K₁)
    (D : Matrix m' n' K₁) :
    f ∘ (w ᵥ* (A ⊗ₖ D)) = (f ∘ w) ᵥ* (A.map f ⊗ₖ D.map f) := by
  ext ⟨s, y⟩
  simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.map_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, map_mul]

end Kron

variable {F G I : Type} [Field F] [Group G] (P : Prescription F G I) {i j k : I} {g h : G}

theorem tensor_apply (a : P.ρ.act i g = j) (A : P.Free i j) (w : P.Block i) :
    P.tensor a A w = (P.σ a ∘ w) ᵥ* (A ⊗ₖ P.δ a) := rfl

theorem tensor_congr {g' : G} (e : g = g') (a : P.ρ.act i g = j) (a' : P.ρ.act i g' = j)
    (A : P.Free i j) : P.tensor a A = P.tensor a' A := by
  subst e
  rfl

/-- At the identity a block map is the action of the free factor. -/
theorem tensor_one (A : P.Free i i) (w : P.Block i) :
    P.tensor (P.ρ.act_one i) A w =
      w ᵥ* (A ⊗ₖ (1 : Matrix (Fin (P.d i)) (Fin (P.d i)) (P.K i))) := by
  have hσ : P.σ (P.ρ.act_one i) ∘ w = w := funext fun x => P.σ_one i (w x)
  rw [tensor_apply, hσ, P.δ_one]

theorem tensor_one_one (w : P.Block i) : P.tensor (P.ρ.act_one i) 1 w = w := by
  rw [tensor_one, one_kronecker_one, vecMul_one]

/-- Block maps compose, with one scalar depending only on the two labels. -/
theorem tensor_comp (a : P.ρ.act i g = j) (b : P.ρ.act j h = k) :
    ∃ c : (P.K k)ˣ, ∀ (A : P.Free i j) (B : P.Free j k) (w : P.Block i),
      P.tensor b B (P.tensor a A w) =
        P.tensor (chain a b) (c.val • (A.map (P.σ b) * B)) w := by
  obtain ⟨c, hc⟩ := P.δ_mul a b
  refine ⟨c, fun A B w => ?_⟩
  have h1 := map_vecMul_kron (P.σ b).toRingEquiv (P.σ a ∘ w) A (P.δ a)
  have h2 : (P.σ b).toRingEquiv ∘ (P.σ a ∘ w) = P.σ (chain a b) ∘ w :=
    funext fun x => P.σ_mul a b (w x)
  rw [h2] at h1
  have hc' : (P.δ a).map (P.σ b).toRingEquiv * P.δ b = c.val • P.δ (chain a b) := hc
  refine (congrArg (· ᵥ* (B ⊗ₖ P.δ b)) h1).trans ?_
  rw [vecMul_vecMul, ← mul_kronecker_mul, hc', kronecker_smul, ← smul_kronecker]
  rfl

/-- An injective block map has a block map along the inverse label as left inverse. -/
theorem tensor_inverse (a : P.ρ.act i g = j) (a' : P.ρ.act j g⁻¹ = i) (A : P.Free i j)
    (hA : Function.Injective (P.tensor a A)) :
    ∃ A' : P.Free j i, ∀ w, P.tensor a' A' (P.tensor a A w) = w := by
  let f : (Fin (P.p i) → P.K j) →ₗ[P.K j] (Fin (P.p j) → P.K j) := A.toLinearMapRight'
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
    have hx' : x ᵥ* A = 0 := hx
    let s₀ : Fin (P.d i) := ⟨0, P.hd i⟩
    let w : P.Block i := fun rs => (P.σ a).symm (if rs.2 = s₀ then x rs.1 else 0)
    have hσ : P.σ a ∘ w = fun rs => if rs.2 = s₀ then x rs.1 else 0 :=
      funext fun rs => (P.σ a).apply_symm_apply _
    have hw : P.tensor a A w = 0 := by
      rw [tensor_apply, hσ]
      funext ⟨r', s'⟩
      have key : ∀ r, ∑ s, (if s = s₀ then x r else 0) * (A r r' * P.δ a s s') =
          x r * A r r' * P.δ a s₀ s' := fun r => by
        simp [ite_mul, mul_assoc]
      have hr : ∑ r, x r * A r r' = 0 := congrFun hx' r'
      simp only [vecMul, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, key]
      rw [← Finset.sum_mul, hr, zero_mul]
      rfl
    have hw0 : w = 0 := hA (hw.trans (map_zero _).symm)
    funext r
    have h0 := congrFun hw0 (r, s₀)
    have h1 : (P.σ a).symm (x r) = 0 := by simpa [w] using h0
    exact (map_eq_zero_iff _ (P.σ a).symm.injective).mp h1
  have hrank : finrank (P.K j) (Fin (P.p i) → P.K j) = finrank (P.K j) (Fin (P.p j) → P.K j) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, P.p_eq a]
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hf
  let e := LinearEquiv.ofBijective f ⟨hf, hs⟩
  let A₁ : Matrix (Fin (P.p j)) (Fin (P.p i)) (P.K j) :=
    LinearMap.toMatrixRight' e.symm.toLinearMap
  have hAA : A * A₁ = 1 := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
    have h1 : Matrix.toLinearMapRight' A₁ = e.symm.toLinearMap :=
      LinearMap.toMatrixRight'.symm_apply_apply _
    rw [h1]
    exact LinearMap.ext fun x => e.symm_apply_apply x
  obtain ⟨c, hc⟩ := tensor_comp P a a'
  refine ⟨(c⁻¹).val • A₁.map (P.σ a'), fun w => ?_⟩
  rw [hc, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, ← Matrix.map_mul, hAA,
    Matrix.map_one _ (map_zero _) (map_one _),
    tensor_congr P (mul_inv_cancel g) (chain a a') (P.ρ.act_one i), tensor_one_one]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Batch
