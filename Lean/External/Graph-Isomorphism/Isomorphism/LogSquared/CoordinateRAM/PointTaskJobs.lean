module

public import Isomorphism.LogSquared.CoordinateRAM.PointNativeSchedule
public import Isomorphism.LogSquared.CoordinateRAM.PointCoverJobs

@[expose] public section

/-! # Reduce the native chart reader to the two actual planned computations -/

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

def schedule (y : ChiefJob) (r : Index y) (q : LinePair y r) :
    (delivery y r q).Plan (width y) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.schedule y.D y.covers y.main (atRow y r) (slots y) y.polar (dimension y) q

def BranchInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      DispatchRow.Plan.Inputs (fun b => schedule (y b) (i b) (q b)) Γ

theorem liftedOfBranches (p : BranchInputs) : ReadsLifted := by
  intro α Γ y h l r hr g q v t m
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have u := prepare h r hr (fun i => (e i).same) t.toLengths
  exact DispatchRow.Plan.read (fun i => schedule (y i) (r i) (q i)) u m
    (p y h l r hr g q v t m)

theorem renderBranches (p : BranchInputs) : JobTape.ReadsObserved := renderAnswer (liftedOfBranches p)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
