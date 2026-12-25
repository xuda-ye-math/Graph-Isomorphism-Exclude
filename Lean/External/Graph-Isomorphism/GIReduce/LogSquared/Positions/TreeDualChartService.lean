module

public import GIReduce.LogSquared.Positions.TreeDualChartSolve

@[expose] public section

/-!
# Install the heavy cyclic solver for every rank over the common characteristic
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

def allRanks : Stack.Cyclic (productAction D M) n :=
  fun _ _ x y _ _ => compareRows D h M b x y main c f

def largeRanks (t : ℕ) : Large D M n r t :=
  fun _ _ _ k _ hk => allRanks D h M b main c f k hk.le

variable [DecidableEq F] (v : V)

def heavyService : ProductSolver D M v r :=
  stackService D M b v (allRanks D h M b main c f) r

def rowAllowance (r u n e : ℕ) :=
  2^(comparisonRate threshold highThreshold * (u+r^2+1)) * (e * n^2 + 2)^184

variable {U W : Submodule F V}

/-- Charge precisely the equal-rank call in Stack.withBases. A rank mismatch
still pays for the construction of the two bases outside this count. -/
def basesCost (a : IndexedBasis F U) (z : IndexedBasis F W) : ℕ := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,z⟩ := z
  by_cases he : i = j
  · subst j
    exact compareRowsCost D h M b (Stack.frame a) (Stack.frame z) main c f
  · exact 0

omit [DecidableEq F] in
theorem basesCost_bound (a : IndexedBasis F U) (z : IndexedBasis F W) :
    basesCost D h M b main c f a z ≤
      rowAllowance r (LinearLayout.mass A w) n (finrank (ZMod p) F) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,z⟩ := z
  by_cases he : i = j
  · subst j
    simp only [basesCost]
    exact compareRows_bound D h M b (Stack.frame a) (Stack.frame z) main c f (Stack.rank_le a b)
  · simp only [basesCost,dite_eq_right he]
    exact Nat.zero_le _

end Chart

end Mixed
end GI.LogSquared.Positions
end

