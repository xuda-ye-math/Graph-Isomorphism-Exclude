module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreTrack
public import Isomorphism.LogSquared.CoordinateRAM.PointActionRender

@[expose] public section

/-! # Separate equal-rank comparisons and light children from trial correction -/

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


def RankAndLight : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      RankRequests i q Γ ∧
        (let _ : ∀ b, Fintype (delivery (y b) (i b) (q b)).board.I :=
           fun b => (schedule (y b) (i b) (q b)).types
         PointBoard.BranchPlan.ReadChildren (d := fun b => (schedule (y b) (i b) (q b)).program)
           (fun b => stored (y b) (i b) (q b)) Γ)

theorem withCorrections (read : ReadsTensor)
    (b : RankAndLight) : SolverInputs := by
  intro α Γ y h l r hr g q v c m
  obtain ⟨u,w⟩ := b y h l r hr g q v c m
  exact ⟨u,w,scheduledCorrection h r hr q read g v c⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
