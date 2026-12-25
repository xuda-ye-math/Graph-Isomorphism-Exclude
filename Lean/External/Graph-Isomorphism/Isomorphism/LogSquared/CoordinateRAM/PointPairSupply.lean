module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairJob
public import Isomorphism.LogSquared.CoordinateRAM.PointPairDisplay
public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixInstall
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreAllowance

@[expose] public section

/-! # Supply the ranked frame tests and transversal bound from chart data -/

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


open PointBoard PointBoard.Correction
include h hr in
theorem supplyRanks {x : α → PointBoard} [∀ i, Fintype (x i).I]
    (e : ∀ i, (branch (y i) (r i)).board = x i)
    (c : CoverTests Γ x)
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u
      (width (y i)) (x i).p) :
    Correction.Display (fun i => vecCode (x i)) (fun i => formCode (x i))
      (fun i => width (y i)) Γ := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext e).symm
  refine displayRanks L (names h r hr c.toLengths) (widthRead h) (squareRoom h)
    (MatrixTests.letters (localMatrices y h r hr) c) ?_ ?_
  · intro β Δ a inc
    exact sizeAt (h.pull a inc) (fun i => r (a i)) (hr.weaken inc)
  intro β Δ a inc j hj k m hk hm
  exact Branch.indexedPair (JobTape.selected (h.pull a inc) (fun i => r (a i)) (hr.weaken inc))
    (pairJob (h.pull a inc) (fun i => r (a i))) j hj hk hm

include h in
theorem supplyAllowance {x : α → PointBoard} (e : ∀ i, (branch (y i) (r i)).board = x i) :
    Correction.Allowance Γ x := by
  obtain rfl : x = (fun i => (branch (y i) (r i)).board) := (funext e).symm
  exact Correction.allowance (upperRead h)
    (Cap.fixed_power ((weight_num h).add (Num.const Γ 2)) 258)
    (fun i => nameUpper (y i) (r i)) (fun i => Native.slots_power (y i).N.action.weight)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
