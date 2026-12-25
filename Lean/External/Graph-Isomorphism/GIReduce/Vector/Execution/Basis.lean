module

public import GIReduce.Vector.Execution.Lifts
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Computing the canonical coefficient basis from group generators

There is one initial reduction of the signed lifts and the rows of
the induced coefficient algebra. Every subsequent product round
has at most k² + k⁴ input rows in the k²-dimensional endomorphism
space. The final answer is independent of the generating list.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M : Subgroup H}
  (E : D.Corrections M U) [DecidableEq F]
  {m n k : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) (hr : rowSpan F rs = U) (u : Basis (Fin k) F U)
  (gs : List (D.batchGroup M U)) {L : Subgroup (D.batchGroup M U)}
  (hg : listGroup gs = L)

def initialRows := inducedRows a b rs hr ++ E.signedRows gs

theorem initialRows_length : (E.initialRows a b rs hr gs).length = m + 2*gs.length := by
  rw [initialRows,List.length_append,inducedRows_length,E.signedRows_length]

def productRows := Products.close (rowEndBasis u) (E.initialRows a b rs hr gs)

include hg in
theorem productRows_span :
    rowSpan F (E.productRows a b rs hr u gs) = (E.testAlgebra L).toSubmodule := by
  apply Products.correct
  · apply Submodule.span_le.mpr
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact E.induced_le L ((inducedRows_span a b rs hr).le (row_mem h))
    · exact E.signedRows_le gs hg (row_mem h)
  · exact Submodule.mul_le.mpr fun _ hx _ hy => (E.testAlgebra L).mul_mem hx hy
  · intro A ha hm
    have hi : (induced C U).toSubmodule ≤ A := by
      rw [← inducedRows_span a b rs hr]
      exact Submodule.span_le.mpr fun _ h => ha (row_mem (List.mem_append_left _ h))
    exact E.signed_le A hi hm gs hg
      (Submodule.span_le.mpr fun _ h => ha (row_mem (List.mem_append_right _ h)))

def generatedBasis : IndexedBasis F (E.testAlgebra L) :=
  explicitBasis (rowEndBasis u) _ (E.productRows a b rs hr u gs)
    (E.productRows_span a b rs hr u gs hg)

theorem generatedBasis_standard : E.generatedBasis a b rs hr u gs hg =
    standardBasis (rowEndBasis u) (E.testAlgebra L).toSubmodule :=
  explicitBasis_eq _ _ _ _

theorem generatedBasis_length : (E.generatedBasis a b rs hr u gs hg).1 ≤ k*k :=
  explicitBasis_length _ _ _ _

end GI.Position.Batches.Context.Corrections
