module

public import GIReduce.Position.Batches.Canonical
public import GIReduce.Position.Batches.TestBasis
public import GIReduce.Position.Budget.Plan

@[expose] public section

/-!
# Computing the coefficient basis while the job is available

Filter the complete eligible list using the target row test. Multiply
its lifts by the induced basis rows and canonically reduce the resulting
generators in the fixed ambient endomorphism basis. Consequently an
identical child question always receives the same coefficient basis.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module BudgetTest

universe v
variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M Y : Subgroup H}
  (E : D.Corrections M U) [DecidableEq F]
  {m n k : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) (hr : rowSpan F rs = U) (u : Basis (Fin k) F U)
  (gs : List (D.batchGroup M U)) (hg : ∀ g, g ∈ gs)
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X]
  (w : M →* Wreath G X) (r : Row X)

def listedKernel := gs.filter (accepts (D.batchMap U w) r)

include hg in
omit [DecidableEq F] in
theorem listedKernel_mem (g : D.batchGroup M U) :
    g ∈ listedKernel gs w r ↔ g ∈ effective (D.batchMap U w) r := by
  rw [listedKernel,List.mem_filter,and_iff_right (hg _)]
  rfl

def kernelTerms := E.testTerms a b rs hr (listedKernel gs w r)

theorem kernelTerms_length : (E.kernelTerms a b rs hr gs w r).length ≤ gs.length*m := by
  rw [kernelTerms,E.testTerms_length]
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

include hg in
theorem kernelTerms_span : rowSpan F (E.kernelTerms a b rs hr gs w r) =
    (E.testAlgebra (effective (D.batchMap U w) r)).toSubmodule :=
  E.testTerms_span a b rs hr _ (listedKernel_mem gs hg w r)

def rowBasis : IndexedBasis F (E.testAlgebra (effective (D.batchMap U w) r)) :=
  explicitBasis (rowEndBasis u) _ (E.kernelTerms a b rs hr gs w r)
    (E.kernelTerms_span a b rs hr gs hg w r)

theorem rowBasis_standard : E.rowBasis a b rs hr u gs hg w r =
    standardBasis (rowEndBasis u) (E.testAlgebra (effective (D.batchMap U w) r)).toSubmodule :=
  explicitBasis_eq _ _ _ _

theorem rowBasis_length : (E.rowBasis a b rs hr u gs hg w r).1 ≤ k*k :=
  explicitBasis_length _ _ _ _

end GI.Position.Batches.Context.Corrections
