module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorLifted

@[expose] public section

/-! # Heavy alphabet lengths from the ordinary chart -/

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


namespace JobTape
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))

include h hr

theorem sizeAt : PointBoard.SizeAt Γ (fun i => (branch (y i) (r i)).board) := by
  apply Branch.sizes (selected h r hr)
  intro a ha hp
  exact plainVectorCount h a ha hp

theorem sizes {x : α → PointBoard}
    (e : ∀ i, (branch (y i) (r i)).board = x i) (h' : PointBoard.Names Γ x) : PointBoard.Sizes Γ x := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext e).symm
  apply h'.readSizes
  intro β Δ t j
  exact sizeAt (h.pull t j) (fun i => r (t i)) (hr.weaken j)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
