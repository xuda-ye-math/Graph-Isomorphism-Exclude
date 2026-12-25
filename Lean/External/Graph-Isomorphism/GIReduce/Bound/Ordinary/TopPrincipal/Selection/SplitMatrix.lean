module
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Finite

public import Mathlib.Algebra.Central.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Matrix coordinates for a finite central simple algebra

The division algebra in the Wedderburn decomposition is a finite field.
Centrality forces its structure map to be an isomorphism. Extending a
matrix representation to a larger field then preserves its size and
takes any family of algebra generators to generators of the new image.
-/

namespace GI.Vector.Affine.Frame.SlotMatrix

open Module TensorProduct

variable (K : Type) [Field K]

theorem matrix [Finite K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] :
    ∃ (n : ℕ) (_ : NeZero n), n ^ 2 = finrank K A ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, hD, hA, hf, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have : Finite D := Module.finite_of_finite K
  let _ := littleWedderburn D
  have := Algebra.IsCentral.of_algEquiv K _ _ e
  have hb := Algebra.IsCentral.baseField_essentially_unique K D (Matrix (Fin n) (Fin n) D)
  let a := e.trans (AlgEquiv.ofBijective (Algebra.ofId K D) hb).symm.mapMatrix
  refine ⟨n, hn, ?_, ⟨a⟩⟩
  rw [a.toLinearEquiv.finrank_eq, finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]

variable (E : Type) [Field E] [Algebra K E] (n : ℕ)

/-- The usual matrix tensor equivalence, regarded as linear over the extension. -/
noncomputable def tensorMatrix :
    E ⊗[K] Matrix (Fin n) (Fin n) K ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) K E).symm.toRingEquiv) fun a => by
    change (matrixEquivTensor (Fin n) K E).symm (a ⊗ₜ[K] 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _),
      Algebra.algebraMap_eq_smul_one]

variable {K n} {V : Type} [AddCommGroup V] [Module K V]

theorem extend [NeZero n] [Nontrivial V] [Module.Finite K V]
    (f : Matrix (Fin n) (Fin n) K →ₐ[K] End K V) {I : Type} (x : I → End K V)
    (hf : f.range = Algebra.adjoin K (Set.range x)) :
    ∃ g : End E (Fin n → E) →ₐ[E] End E (E ⊗[K] V),
      Function.Injective g ∧
      g.range = Algebra.adjoin E (Set.range fun i => (x i).baseChange E) := by
  have : Nontrivial (E ⊗[K] V) := finrank_pos_iff.mp (by
    rw [finrank_baseChange]
    exact finrank_pos)
  let C := Algebra.adjoin E (Set.range fun i => (x i).baseChange E)
  let b := End.baseChangeHom K E V
  let h := AlgHom.liftEquiv K E _ _ (b.comp f)
  let r := h.comp (tensorMatrix K E n).symm.toAlgHom
  let g := r.comp Matrix.toLinAlgEquiv'.symm.toAlgHom
  have hi : Function.Injective r := r.toRingHom.injective
  refine ⟨g, hi.comp Matrix.toLinAlgEquiv'.symm.injective, le_antisymm ?_ ?_⟩
  · have hle : f.range ≤ (C.restrictScalars K).comap b := by
      rw [hf]
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    have hh (t : E ⊗[K] Matrix (Fin n) (Fin n) K) : h t ∈ C := by
      induction t using TensorProduct.inductionOn with
      | tmul a m =>
        change a • b (f m) ∈ C
        exact C.smul_mem (hle (show f m ∈ f.range from ⟨m,rfl⟩)) a
      | add s t hs ht =>
        rw [map_add]
        exact C.add_mem hs ht
    rintro _ ⟨m,rfl⟩
    exact hh _
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    have hx : x i ∈ f.range := by
      rw [hf]
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    obtain ⟨m,hm⟩ := hx
    refine ⟨Matrix.toLinAlgEquiv' (tensorMatrix K E n (1 ⊗ₜ[K] m)), ?_⟩
    change h ((tensorMatrix K E n).symm (Matrix.toLinAlgEquiv'.symm
      (Matrix.toLinAlgEquiv' (tensorMatrix K E n (1 ⊗ₜ[K] m))))) = _
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    change (1 : E) • b (f m) = _
    rw [one_smul]
    exact congrArg b hm

end GI.Vector.Affine.Frame.SlotMatrix
