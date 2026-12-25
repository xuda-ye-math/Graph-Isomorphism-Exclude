module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightSupply
public import Isomorphism.LogSquared.CoordinateRAM.PointLightTicketData
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreClose

@[expose] public section

/-! # Supply the installed light child answers from the scheduled chart -/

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



open PointBoard PointBoard.BranchPlan GI.RAM.First.Quartic.Inflation.Affine.Mixed
include h hr in
theorem scheduledLight (ch : LightRAM.Choices)
    (cut : PermList Γ (fun i => cutRows (y i) (r i)))
    (q : ∀ i, LinePair (y i) (r i)) (v : SampleChart.Views Γ r q)
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board)) :
    let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
      fun i => (schedule (y i) (r i) (q i)).types
    ReadChildren (d := fun i => (schedule (y i) (r i) (q i)).program)
      (fun i => stored (y i) (r i) (q i)) Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  have z := supplyLightBoard h r hr cut q t
  have a := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at a
  have price := (rowPrice h r).congr fun i =>
    congrArg (fun b : PointBoard => GI.LogSquared.Positions.Mixed.Chart.rowCap b.u (width (y i))) (a i).same
  have m : MatrixTests Γ (fun i => (delivery (y i) (r i) (q i)).board) := by
    rw [← funext (fun i => (a i).same)]
    exact localMatrices y h r hr
  have w : ForwardAction r q Γ := forwardFromTensor r q actualTensor h hr cut t
  unfold ForwardAction at w
  let s := fun i => setup (y i) (r i) (q i)
  have f := sizes h r hr (fun i => (a i).same) z.names
  with_reducible_and_instances
    exact StackRead.children s ch (StackRead.dataOnTickets s z price (m.letters t) f
      (arithmetic r q h v) (sampleSeeds r q v) w)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
