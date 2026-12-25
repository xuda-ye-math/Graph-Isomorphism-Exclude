module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRealize
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameOperator
public import Isomorphism.LogSquared.CoordinateRAM.PointBranchScan

@[expose] public section

/-! # The scanned representative and the selected action use the same frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open FramePlay
variable (y : ChiefJob) (i : Index y) (g : Tape.Element (ambientBoard y i))
    (x : (tensorGrid y i g).X) (hx : Placed y i (gridSlot y i g x))

abbrev routeBlock (q : Placed y i (gridSlot y i g x)) : Block y i :=
  movableIndex y i (gridSlot y i g x) q

abbrev routeTarget (q : Placed y i (gridSlot y i g x)) : (tensorGrid y i g).X :=
  @Tape.repSlot _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
    (Fintype.ofFinite _) _ (slots y) ⟨x,q⟩

abbrev routeElement (q : Placed y i (gridSlot y i g x)) : stabilizerAt y i :=
  @Tape.returnTo _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
    (Fintype.ofFinite _) _ (slots y) (routeBlock y i g x q)

theorem jobRealizes :
    (tensorGrid y i g).Realizes x (routeTarget y i g x hx)
      (SampleChart.genuine y i (routeElement y i g x hx)) (passage y i g x hx).target := by
  revert g
  delta routeTarget routeElement routeBlock passage paths gridSlot Placed MovesHere
    tensorGrid ambientBoard movableIndex SampleChart.genuine family Tape.rowFamily id
  with_reducible_and_instances
    exact @Tape.rowRealizes _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
      (Fintype.ofFinite _) _ (slots y) _ (slotOrder_spec y)

end JobTape
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
