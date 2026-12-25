module

public import Isomorphism.LogSquared.CoordinateRAM.PointStoredSchedule
public import Isomorphism.LogSquared.CoordinateRAM.PointSampleJobs

@[expose] public section

/-! # Use the actual cut readers on every selected chart -/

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

def stored (y : ChiefJob) (r : Index y) (q : LinePair y r) : (schedule y r q).Store := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.scheduledStore y.D y.covers y.main (atRow y r) (slots y) y.polar (dimension y) q

def SectionInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      DispatchRow.Plan.Required (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

theorem renderSections (p : SectionInputs) : JobTape.ReadsObserved := by
  apply renderSamples
  intro α Γ y h l r hr g q views t m
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have u := prepare h r hr (fun i => (e i).same) t.toLengths
  have c := Eq.mp (congrArg (PointBoard.CutRow.Colors Γ)
    (funext fun i => (e i).same)) (colors h r hr)
  exact DispatchRow.Plan.inputsOfSections (fun i => schedule (y i) (r i) (q i))
    (fun i => stored (y i) (r i) (q i)) u c (p y h l r hr g q views t m)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
