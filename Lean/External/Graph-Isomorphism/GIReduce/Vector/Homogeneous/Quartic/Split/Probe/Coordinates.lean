module

public import GIReduce.Algebra.Finite.Scalar.Operators
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section

/-!
# Compressing both lists of a coordinate system

Use elimination on the rows and on the column tests separately. The
resulting width is bounded by the intrinsic dimension, even if both
input lists were redundant. No choice of a hidden simple module or
of an abstract basis is used to form the reduced coordinates.
-/

namespace GI.FiniteAlgebra.Coordinates

open Module

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    (a : Coordinates F V)

def evaluationAt (v : V) : (V →ₗ[F] F) →ₗ[F] F where
  toFun c := c v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reducedTests := echelon a.tests (a.gens.map evaluationAt)

theorem reduced_tests :
    rowSpan F a.reducedTests = rowSpan F a.tests ∧
      LinearIndependent F a.reducedTests.get := by
  apply echelon_correct
  intro c _ hc
  exact LinearMap.ext (a.zero_of_gens c (fun v hv =>
    hc _ (List.mem_map.mpr ⟨v,hv,rfl⟩)))

def thin : Coordinates F V where
  gens := echelon a.gens a.tests
  tests := a.reducedTests
  spans := (echelon_correct a.gens a.tests (fun x _ => a.separates x)).1.trans a.spans
  separates v hv := by
    have hk : rowSpan F a.reducedTests ≤ (evaluationAt v).ker :=
      Submodule.span_le.mpr fun c hc => LinearMap.mem_ker.mpr (hv c hc)
    rw [a.reduced_tests.1] at hk
    exact a.separates v (fun c hc => LinearMap.mem_ker.mp (hk (Submodule.subset_span hc)))

theorem thin_width [FiniteDimensional F V] :
    max a.thin.gens.length a.thin.tests.length ≤ finrank F V := by
  apply max_le
  · have h := (echelon_correct a.gens a.tests (fun x _ => a.separates x)).2.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact h
  have h := a.reduced_tests.2.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_linearMap_self] at h
  exact h

end GI.FiniteAlgebra.Coordinates
