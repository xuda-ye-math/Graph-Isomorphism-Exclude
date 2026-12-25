module

public import GIReduce.Position.Batches.Generated
public import GIReduce.Algebra.Finite.Canonical
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# A basis depending only on the ambient coordinates and the subspace

The semantic specification can start from any finite basis of the
subspace. The implementation computes the same basis from a supplied
spanning list, using canonical reduction in the ambient space.
-/

noncomputable section

namespace GI.Position.Batches

open GI.FiniteAlgebra Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [DecidableEq F]
  {n : ℕ} (b : Basis (Fin n) F V) (U : Submodule F V)

abbrev IndexedBasis (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  Σ m : ℕ, Basis (Fin m) F V

def chooseRows (b : Basis (Fin n) F V) (U : Submodule F V) : List V :=
  let := Module.Finite.of_basis b
  let a := Module.finBasis F U
  ((List.finRange (finrank F U)).map a).map U.subtype

omit [DecidableEq F] in
theorem chooseRows_span : rowSpan F (chooseRows b U) = U := by
  rw [chooseRows,row_span_map,rowSpan_basis,Submodule.map_subtype_top]

def explicitBasis (xs : List V) (h : rowSpan F xs = U) : IndexedBasis F U :=
  ⟨_,rowsBasis (canonicalBasisRows xs b) ((canonical_correct xs b).2.1.trans h)
    (canonical_correct xs b).2.2⟩

def standardBasis := explicitBasis b U (chooseRows b U) (chooseRows_span b U)

theorem explicitBasis_eq (xs : List V) (h : rowSpan F xs = U) :
    explicitBasis b U xs h = standardBasis b U := by
  have he := canonical_unique xs (chooseRows b U) b (h.trans (chooseRows_span b U).symm)
  have f : ∀ (rs ss : List V) (_ : rs = ss) (hr : rowSpan F rs = U)
      (hs : rowSpan F ss = U) (hi : LinearIndependent F rs.get)
      (hj : LinearIndependent F ss.get),
      (⟨_,rowsBasis rs hr hi⟩ : IndexedBasis F U) = ⟨_,rowsBasis ss hs hj⟩ := by
    rintro _ _ rfl _ _ _ _
    rfl
  exact f _ _ he _ _ _ _

theorem explicitBasis_length (xs : List V) (h : rowSpan F xs = U) :
    (explicitBasis b U xs h).1 ≤ n := (canonical_correct xs b).1

end GI.Position.Batches
