module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankAlgebra
public import Isomorphism.LogSquared.CoordinateRAM.PointRankRoom
public import Isomorphism.LogSquared.CoordinateRAM.PointRankLetters
public import Isomorphism.LogSquared.FrameRAM.Equipped

@[expose] public section

/-! # All data for the recursive sweep come from the displayed root chart -/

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

theorem passiveUnit (q : α → Query) :
    Node.PointsRead Γ (fun i => (q i).node) (fun _ => [()]) :=
  Node.trivialPoints (a := fun i => (q i).node) (fun _ => ())
    (fun _ => inferInstanceAs (Subsingleton Unit))

theorem equipped (h : Displayed Γ q)
    (d : Node.Entry Γ (fun i => (q i).node) (fun i => (q i).sitesAt)) :
    Node.Equipped Γ (fun i => (q i).node) :=
  ⟨fun i => (q i).sitesAt,fun _ => [()],fun i => (q i).world,fun i => (q i).room,
    fun i => (q i).book,d,passiveUnit q,cuts h,roomReady h,bookRead h,readAlgebra h⟩

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
