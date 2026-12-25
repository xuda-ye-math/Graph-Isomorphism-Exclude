module

public import GIReduce.LogSquared.Positions.OrderReply
public import GIReduce.LogSquared.Positions.TreeDualChartJob

@[expose] public section

/-!
# Run a full chart comparison and charge the prime dimension of its stack
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)
open GI.FiniteAlgebra.Transport GI.LogSquared.Models
open scoped Stack
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
variable [Fintype ι] [Fact p.Prime]
    {F V : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] (M : LineModel A F V)
    {n k : ℕ} (b : Basis (Fin n) F V) (x y : Stack.Rows F V k)

variable (main : CFSG) (c : CoverFacts) (f : PolarFacts)

def rawRows : Stack.Reply (rowSolutions D M x y) :=
  ((heavyFamily D h).compare (rowJob D h M b x y) (row_solvable D h M b x y) main c f).result

/-- A positive-rank comparison exposes only its solution set in a fixed
presentation. Auxiliary bases and the representatives chosen in the tree
need not be reproduced by the bit algorithm. At rank zero the original
list of seeds is already prescribed. -/
def compareRows : Stack.Reply (rowSolutions D M x y) :=
  let _ := product_finite D
  let z := rawRows D h M b x y main c f
  if k = 0 then z else GI.Service.Domain.Ordered.reply (productDomain D) z

theorem compareRows_zero (hk : k = 0) :
    compareRows D h M b x y main c f = rawRows D h M b x y main c f := by
  simp only [compareRows,ite_eq_left hk]

theorem compareRows_positive (hk : 0 < k) :
    (compareRows D h M b x y main c f).answer =
      (rawRows D h M b x y main c f).answer.map
        (GI.Service.Domain.Ordered.normal (productDomain D)) := by
  simp only [compareRows,ite_eq_right hk.ne']
  rfl

def compareRowsCost :=
  (heavyFamily D h).comparisonCost (rowJob D h M b x y) (row_solvable D h M b x y) main c f

theorem compareRows_bound (hk : k ≤ n) :
    compareRowsCost D h M b x y main c f ≤
      2^(comparisonRate threshold highThreshold * (LinearLayout.mass A w+r^2+1)) *
        (finrank (ZMod p) F * n^2 + 2)^184 := by
  refine ((heavyFamily D h).comparison_bound (rowJob D h M b x y)
    (row_solvable D h M b x y) main c f).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_right (heavy_widthSum D h) _) _))
  · rw [pow_two]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)) _) _

theorem compareRows_joint (hk : k ≤ n) :
    let z := compareRows D h M b x y main c f
    answers z.answer = rowSolutions D M x y ∧ BudgetTest.Short z.answer ∧
    compareRowsCost D h M b x y main c f ≤
      2^(comparisonRate threshold highThreshold * (LinearLayout.mass A w+r^2+1)) *
        (finrank (ZMod p) F * n^2 + 2)^184 := by
  intro z
  exact ⟨z.sound,z.short,compareRows_bound D h M b x y main c f hk⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end
