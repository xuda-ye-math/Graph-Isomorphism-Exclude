module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTrial

@[expose] public section

/-! # Compute every successful correction from the corresponding chart registers -/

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
open GI.RAM.ShortRead
variable {x : α → PointBoard} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (width (y i))} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, StackRead.Setup (w i))

include h hr in
theorem correctFromChart
    (e : ∀ i, (branch (y i) (r i)).board = x i)
    (c : CoverTests Γ x)
    (a : StackRead.Acts s Γ) (f : StackRead.Arithmetic s Γ) (v : StackRead.Seeds s Γ) :
    ReadsCorrection d Γ := by
  intro β Δ j inc t _ ht _ z _ hz
  have hc := c.pull inc
  have b := h.pull j inc
  have p := prepare b (fun i => r (j i)) (hr.weaken inc) (fun i => e (j i)) hc.toLengths
  have showRanks := supplyRanks b (fun i => r (j i)) (hr.weaken inc)
    (fun i => e (j i)) hc (fun i => (d (j i)).layout)
  have cap := supplyAllowance b (fun i => r (j i)) (fun i => e (j i))
  have ker := Correction.trialKernel z p hc showRanks hz
  exact StackRead.trialFromKernel (fun i => s (j i)) t z
    (StackRead.Acts.pull s a inc) (StackRead.Arithmetic.pull s f inc) (StackRead.Seeds.pull s v inc)
    hc p (widthRead b) (squareRoom b) cap ht hz ker

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
