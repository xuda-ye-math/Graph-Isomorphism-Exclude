module

public import GIReduce.LogSquared.Positions.TreeDualChartFamily

@[expose] public section

/-!
# A comparison on stacked rows over the original target field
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

abbrev rowSolutions :=
  mixedSet (Stack.action (Fin k → F) (productAction D M)) (End F (Fin k → F)) x y

include b in
def rowJob : Cyclic (ZMod p) (Full (heavyFamily D h).T Unit)
    (finrank (ZMod p) F * (k*n)) (Stack.Reply (rowSolutions D M x y)) := by
  let _ := Module.Finite.of_basis b
  exact {
    H := HeavyProduct D
    incl := heavyEmbedding D h
    injective := heavyEmbedding_injective D h
    seeds := heavySeeds D
    F := F
    V := Stack.Rows F V k
    C := End F (Fin k → F)
    task := Stack.context (Fin k → F) (productAction D M) (product_one D M)
    x := x
    y := y
    size := congrArg (finrank (ZMod p) F * ·) (Stack.dimension b k)
    restore := id }

theorem row_solvable : Group.IsSolvable (perm (rowJob D h M b x y).incl).toPerm.range :=
  heavyEmbedding_solvable D h

end Chart

end Mixed
end GI.LogSquared.Positions
end

