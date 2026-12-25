module

public import GIReduce.Position.Batches.Induced
public import GIReduce.Position.Batches.Align

@[expose] public section

/-!
# Building a test algebra basis from the enumerated elements

For each listed element of a test subgroup, multiply its fixed lift
by every generating row of the induced coefficient algebra. The
resulting list spans the test algebra. Reduction in the ambient row
endomorphism basis returns at most the square of the span dimension.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M : Subgroup H}
  (E : D.Corrections M U) [DecidableEq F]
  {m n k : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) (hr : rowSpan F rs = U)
  (gs : List (D.batchGroup M U)) {L : Subgroup (D.batchGroup M U)}
  (hg : ∀ g, g ∈ gs ↔ g ∈ L)

def testTerms : List (RowEnd F U) :=
  (gs ×ˢ inducedRows a b rs hr).map fun z => (E.lift z.1).val * z.2

theorem testTerms_length : (E.testTerms a b rs hr gs).length = gs.length*m := by
  rw [testTerms,List.length_map,List.length_product,inducedRows_length]

include hg in
theorem testTerms_span :
    rowSpan F (E.testTerms a b rs hr gs) = (E.testAlgebra L).toSubmodule := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨⟨g,u⟩,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨h₁,h₂⟩ := List.mem_product.mp hu
    exact (E.testAlgebra L).mul_mem (E.lift_mem ((hg g).mp h₁))
      (E.induced_le L ((inducedRows_span a b rs hr).le (row_mem h₂)))
  · rw [E.testAlgebra_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg',u,hu,rfl⟩
    let f := LinearMap.mulLeft F (E.lift g).val
    have h : rowSpan F (inducedRows a b rs hr) ≤
        (rowSpan F (E.testTerms a b rs hr gs)).comap f := by
      apply Submodule.span_le.mpr
      intro z hz
      exact row_mem (List.mem_map.mpr ⟨(g,z),List.mem_product.mpr
        ⟨(hg g).mpr hg',hz⟩,rfl⟩)
    rw [inducedRows_span] at h
    exact h hu

variable (c : Basis (Fin k) F U)

def testRows : List (RowEnd F U) :=
  basisRows (rowEndBasis c) (E.testTerms a b rs hr gs)

include hg in
theorem testRows_correct :
    let xs := E.testRows a b rs hr gs c
    xs.length ≤ k*k ∧ LinearIndependent F xs.get ∧
      rowSpan F xs = (E.testAlgebra L).toSubmodule := by
  obtain ⟨h₁,h₂,h₃⟩ := basisRows_correct (rowEndBasis c) (E.testTerms a b rs hr gs)
  exact ⟨h₁,h₃,h₂.trans (E.testTerms_span a b rs hr gs hg)⟩

def testBasis : Basis (Fin (E.testRows a b rs hr gs c).length) F (E.testAlgebra L) :=
  rowsBasis _ (E.testRows_correct a b rs hr gs hg c).2.2
    (E.testRows_correct a b rs hr gs hg c).2.1

theorem testBasis_apply (i : Fin (E.testRows a b rs hr gs c).length) :
    (E.testBasis a b rs hr gs hg c i).val = (E.testRows a b rs hr gs c).get i :=
  rowsBasis_apply _ _ _ _

end GI.Position.Batches.Context.Corrections
