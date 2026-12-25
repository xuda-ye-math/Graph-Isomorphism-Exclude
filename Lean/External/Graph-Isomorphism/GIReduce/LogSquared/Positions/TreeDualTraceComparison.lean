module

public import GIReduce.LogSquared.Positions.TreeDualTracePrice

@[expose] public section

/-!
# Return the corrected answer and the nested comparison estimate for any input radius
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

private theorem raised_exponent (W r b A : ℕ) :
    A * (W + (max r b)^2) ≤ (A * (b^2+1)) * (W+r^2+1) := by
  rw [Nat.mul_assoc, Nat.add_assoc W, Nat.mul_add (b^2+1) W]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (radius_charge r b))

open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


variable [Fintype Y] [DecidableEq Y]
    (main : CFSG) (c : CoverFacts) (f : PolarFacts)

/-- Count frame dimensions squared, direct and final passive visits,
and the leaf work bounds. This is an abstract trace cost, not a RAM cost. -/
def RootFamily.comparisonCost :=
  A.raise.traceCost j hs (mathematicalKit p main c f) (le_max_right _ _)

def comparisonRate (t b : ℕ) := traceRate t * (b^2+1)

theorem RootFamily.comparison_bound :
    A.comparisonCost j hs main c f ≤
      2^(comparisonRate threshold highThreshold * (A.widthSum+r^2+1)) * (d+2)^184 := by
  refine (A.raise.trace_price j hs (mathematicalKit p main c f) (le_max_right _ _)).trans ?_
  rw [A.same_width,comparisonRate]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (raised_exponent _ _ _ _))

theorem RootFamily.comparison_joint :
    let y := A.compare j hs main c f
    answers y.result.answer = mixedSet j.task.action j.C j.x j.y ∧
    BudgetTest.Short y.result.answer ∧
    (∀ g, y.result.answer = some g → j.task.move g.rep y.unit j.x = j.y) ∧
    A.comparisonCost j hs main c f ≤
      2^(comparisonRate threshold highThreshold * (A.widthSum+r^2+1)) * (d+2)^184 := by
  obtain ⟨ha,hb,hc⟩ := A.compare_spec j hs main c f
  exact ⟨ha,hb,hc,A.comparison_bound j hs main c f⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

