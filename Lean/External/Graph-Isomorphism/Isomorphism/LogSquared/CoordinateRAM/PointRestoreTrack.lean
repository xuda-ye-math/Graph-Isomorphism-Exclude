module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreChart
public import Isomorphism.LogSquared.CoordinateRAM.PointActionInstall
public import Isomorphism.LogSquared.CoordinateRAM.PointStackRequests

@[expose] public section

/-! # Read the scheduled correction on actual chart calls -/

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


open PointBoard PointBoard.BranchPlan
variable (q : ∀ i, LinePair (y i) (r i))

include h hr in
theorem scheduledCorrection (read : ReadsTensor)
    (cut : PermList Γ (fun i => cutRows (y i) (r i)))
    (v : SampleChart.Views Γ r q)
    (t : CoverTests Γ (fun i => (delivery (y i) (r i) (q i)).board)) :
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  ReadsCorrection (fun i => (schedule (y i) (r i) (q i)).program) Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have a : ForwardAction r q Γ := forwardFromTensor r q read h hr cut t
  intro _ β Δ j inc
  exact correctFromChart h r hr (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i))
    (fun i => (e i).same) t a (arithmetic r q h v) (sampleSeeds r q v) inc

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
