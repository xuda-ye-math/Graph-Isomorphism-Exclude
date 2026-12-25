module

public import GITheory.LogSquared.Positions.FrameBudget

@[expose] public section

/-!
# The frame test is itself a pointwise stabilizer on the annihilator bases
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

def reciprocal (x : A.Frame) : A.Frame :=
  (Marks.basisList (fun i => (A.dual x i).dualCoannihilator),
   Marks.basisList (fun i => (A.primal x i).dualAnnihilator))

theorem reciprocal_row (x : A.Frame) : A.row (A.reciprocal x) = A.test x := by
  unfold row test
  apply iInf_congr
  intro i
  simp only [reciprocal,primal,dual,Marks.basis_space,Movement.tested,inf_comm]

theorem reciprocal_length (x : A.Frame) :
    A.length (A.reciprocal x) ≤ 2 * ∑ i, finrank (A.E i) (A.V i) := by
  simp only [length,reciprocal,Marks.basis_length,two_mul]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun i _ => Submodule.finrank_le _
  apply Finset.sum_le_sum
  intro i _
  exact (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq

end Named

end GI.LogSquared.Positions
end

