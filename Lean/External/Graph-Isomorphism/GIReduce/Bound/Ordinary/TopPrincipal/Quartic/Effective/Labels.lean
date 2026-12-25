module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Motion
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Lines

@[expose] public section

/-!
# Testing a line label with projective matrices

The supplied matrix of the local action may differ from the chosen
lift by an arbitrary nonzero scalar. Its fourth power cancels from the
two sides of the intertwining test.
-/

namespace GI.Vector.Coordinates.LineBasis

open Module GI.FiniteAlgebra Decompose.Effective
open scoped Kronecker TensorProduct

variable {F G U R : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]

theorem intertwines {ρ : ProjectiveRight F G U} (L : LineBasis ρ) (i j : L.I) (g : G) :
    (ρ.act g).toLinearMap * Decompose.Units.matrix L.b i i =
      Decompose.Units.matrix L.b j j * (ρ.act g).toLinearMap ↔ L.labels.act i g = j := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc⟩ := L.moves_label i g
    have he := DFunLike.congr_fun h (L.b i)
    simp only [mul_apply_eq_comp,LinearEquiv.coe_toLinearMap,Decompose.Units.on_basis,↓reduceIte,hc,
      map_smul,hn,smul_zero] at he
    exact smul_ne_zero c.ne_zero (L.b.ne_zero _) he
  · rintro rfl
    apply L.b.ext
    intro k
    obtain ⟨c,hc⟩ := L.moves_label k g
    by_cases hk : k = i
    · subst k
      simp [Decompose.Units.on_basis,hc]
    · have hn : L.labels.act k g ≠ L.labels.act i g := (L.labels.actEquiv g).injective.ne hk
      simp [Decompose.Units.on_basis,hc,hk,hn]

variable [Fintype R] [DecidableEq R] (a : Basis R F U) (σ : ProjectiveRight F G U)
    (g : G) (T : Matrix R R F)
    (hT : ∃ c : Fˣ, T = (c : F) • LinearMap.toMatrixAlgEquiv a (σ.act g).toLinearMap)

include hT in
theorem fourth_matrix :
    ∃ c : Fˣ, (T ⊗ₖ T) ⊗ₖ (T ⊗ₖ T) = (c : F) • LinearMap.toMatrixAlgEquiv (fourBasis a)
      ((projectiveFour σ).act g).toLinearMap := by
  obtain ⟨c,rfl⟩ := hT
  refine ⟨(c*c)*(c*c),?_⟩
  have he : ((projectiveFour σ).act g).toLinearMap =
      TensorProduct.map (TensorProduct.map (σ.act g).toLinearMap (σ.act g).toLinearMap)
        (TensorProduct.map (σ.act g).toLinearMap (σ.act g).toLinearMap) := rfl
  rw [he]
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Units.val_mul,
    fourBasis,Spectrum.tensor_matrix]

include hT in
theorem moves_test [DecidableEq F] {rs : List R} (hr : Listing rs)
    (L : LineBasis (projectiveFour σ)) (i j : L.I)
    (A B : Matrix (Four R) (Four R) F)
    (ha : A = LinearMap.toMatrixAlgEquiv (fourBasis a) (Decompose.Units.matrix L.b i i))
    (hb : B = LinearMap.toMatrixAlgEquiv (fourBasis a) (Decompose.Units.matrix L.b j j)) :
    (Decompose.Effective.moves rs T A B).run arithmetic = true ↔ L.labels.act i g = j := by
  obtain ⟨c,hc⟩ := fourth_matrix a σ g T hT
  rw [moves_run hr,hc,ha,hb,smul_mul_assoc,mul_smul_comm,
    (smul_right_injective _ c.ne_zero).eq_iff,← map_mul,← map_mul,
    (LinearMap.toMatrixAlgEquiv (fourBasis a)).injective.eq_iff]
  exact L.intertwines i j g

end GI.Vector.Coordinates.LineBasis
