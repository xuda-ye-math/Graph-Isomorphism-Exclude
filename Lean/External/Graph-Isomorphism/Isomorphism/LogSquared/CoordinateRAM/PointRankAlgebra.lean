module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankEntry
public import Isomorphism.LogSquared.FrameRAM.Ring

@[expose] public section

/-! # Read the full matrix algebra using the injected source frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

theorem coefficients_injective (t : Query) : Function.Injective t.node.coeffMap := by
  intro x y he
  apply LinearMap.ext
  intro v
  apply t.left_injective
  have eq : t.left.comp x = t.left.comp y :=
    DFunLike.congr_fun (congrArg MulOpposite.unop he) t.node.left
  exact DFunLike.congr_fun eq v

theorem readAlgebra (h : Displayed Γ q) :
    Nonunit.Visible Γ (fun i => (q i).node.scalarBasis) :=
  (nodeData h).algebra (fun i => (q i).coefficients_injective)

theorem certify (h : Displayed Γ q) (r : Computed Γ q) :
    Node.Certified Γ (fun i => (q i).node) :=
  (nodeData h).certificate (readAlgebra h) r

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
