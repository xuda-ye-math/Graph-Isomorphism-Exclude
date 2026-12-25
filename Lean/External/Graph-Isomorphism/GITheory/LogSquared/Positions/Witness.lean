module

public import GITheory.LogSquared.Positions.Named
public import GITheory.LogSquared.Positions.Bases

@[expose] public section

/-!
# The canonical frame witnesses the exact movement threshold
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)
variable [Fintype I]

def witness (Y : Subgroup G) : A.Frame :=
  (Marks.basisList (fun i => Movement.differences (A.action i) Y),
   Marks.basisList (fun i => (Movement.fixed (A.action i) Y).dualAnnihilator))

theorem witness_length (Y : Subgroup G) : A.length (A.witness Y) = A.movement Y := by
  simp only [length,witness,Marks.basis_length,movement,Movement.amount,Finset.sum_add_distrib]

theorem witness_le (Y : Subgroup G) : Y ≤ A.test (A.witness Y) := by
  apply le_iInf
  intro i
  simp only [primal,dual,witness,Marks.basis_space]
  exact Movement.smallest (A.action i) Y

theorem frame_iff (Y : Subgroup G) (r : ℕ) :
    A.movement Y ≤ r ↔ ∃ x : A.Frame, A.length x ≤ r ∧ Y ≤ A.test x :=
  ⟨fun h => ⟨A.witness Y,(A.witness_length Y).trans_le h,A.witness_le Y⟩,
    fun ⟨_,h,hx⟩ => (A.movement_le hx).trans h⟩

end Named

end GI.LogSquared.Positions
end

