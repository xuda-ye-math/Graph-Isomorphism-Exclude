module

public import GIReduce.Vector.Execution.Basis
public import GIReduce.Position.Budget.Kernel
public import GITheory.Position.Budget.Batch

@[expose] public section

/-!
# Generating lifts for a single vector job

Only the small-index coset orbit of the effective row subgroup
is traversed. Its Schreier generators determine the signed rows.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module BudgetTest WreathAction

universe v
variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M : Subgroup H}
  (E : D.Corrections M U) [DecidableEq F]
  {m n k : ℕ} (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs : List V) (hr : rowSpan F rs = U) (u : Basis (Fin k) F U)
  (gs : List (D.batchGroup M U)) (hg : listGroup gs = ⊤)
  {G X : Type v} [Group G] [DecidableEq G] [DecidableEq X] [Fintype X] [Finite H]
  (w : M →* Wreath G X) (r : Row X) (t : ℕ)
  (hl : ∀ i, Nat.card (localMap w i).range ≤ 2^t)

def kernelGenerators := generators (D.batchMap U w) r gs (Fintype.card X) t

include hg hl in
omit [DecidableEq F] in
theorem kernelGenerators_complete :
    listGroup (kernelGenerators gs w r t) = effective (D.batchMap U w) r := by
  rw [effective_eq]
  exact generated _ _ _ _ _ hg Nat.card_eq_fintype_card.symm
    (fun i => (restricted_image w i).trans (hl i))

def jobBasis : IndexedBasis F (E.testAlgebra (effective (D.batchMap U w) r)) :=
  E.generatedBasis a b rs hr u (kernelGenerators gs w r t)
    (kernelGenerators_complete gs hg w r t hl)

theorem jobBasis_standard : E.jobBasis a b rs hr u gs hg w r t hl =
    standardBasis (rowEndBasis u) (E.testAlgebra (effective (D.batchMap U w) r)).toSubmodule :=
  E.generatedBasis_standard _ _ _ _ _ _ _

theorem jobBasis_length : (E.jobBasis a b rs hr u gs hg w r t hl).1 ≤ k*k :=
  E.generatedBasis_length _ _ _ _ _ _ _

theorem jobRows_length :
    (E.initialRows a b rs hr (kernelGenerators gs w r t)).length ≤
      m + 4 * (kernel (D.batchMap U w) r).index * gs.length := by
  rw [E.initialRows_length]
  refine Nat.add_le_add_left (le_trans (Nat.mul_le_mul_left 2
    (generators_length (D.batchMap U w) r gs (Fintype.card X) t)) ?_) _
  exact le_of_eq (by ring)

end GI.Position.Batches.Context.Corrections
