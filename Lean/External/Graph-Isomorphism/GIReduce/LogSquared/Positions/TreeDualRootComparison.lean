module

public import GIReduce.LogSquared.Positions.TreeDualRootRun

@[expose] public section

/-!
# Handle every radius without imposing a lower threshold on the caller
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

def RootFamily.raise : RootFamily p (max r highThreshold) where
  I := A.I
  T := A.T
  L := A.L
  prime := A.prime
  faithful := A.faithful
  count := A.count.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  width i := (A.width i).trans (le_max_left _ _)

omit [Fact p.Prime] in
theorem RootFamily.same_width : A.raise.widthSum = A.widthSum := rfl

theorem radius_charge (r b : ℕ) :
    (max r b)^2 ≤ (b^2+1)*(r^2+1) := by
  rcases le_total r b with h|h
  · rw [max_eq_right h]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · rw [max_eq_left h]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

variable [Fintype Y] [DecidableEq Y]
    (main : CFSG) (c : CoverFacts) (f : PolarFacts)

def RootFamily.compare : Corrected j.task j.x j.y :=
  A.raise.answer j hs (mathematicalKit p main c f) (le_max_right _ _)

theorem RootFamily.compare_spec :
    let y := A.compare j hs main c f
    answers y.result.answer = mixedSet j.task.action j.C j.x j.y ∧
    BudgetTest.Short y.result.answer ∧
    (∀ g, y.result.answer = some g → j.task.move g.rep y.unit j.x = j.y) :=
  A.raise.correct j hs (mathematicalKit p main c f) (le_max_right _ _)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

