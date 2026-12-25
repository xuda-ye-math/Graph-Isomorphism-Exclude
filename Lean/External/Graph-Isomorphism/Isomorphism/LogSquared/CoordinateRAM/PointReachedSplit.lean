module

public import Isomorphism.LogSquared.CoordinateRAM.PointReachedSuccess
public import Isomorphism.LogSquared.CoordinateRAM.PointReachedJobs

@[expose] public section

/-! # Separate span, successful prefix and trial correction reads -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace DispatchRow.Plan
open PointBoard PointBoard.BranchPlan

variable {d : α → DispatchRow} {w : α → ℕ} (p : ∀ i, (d i).Plan (w i))
    (u : ∀ i, (p i).Store)

def SplitInputs (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadSpans (d := fun i => (p i).program) u Γ ∧
    ReadPrefixes (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ

theorem componentsOfSplit (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (r : SplitInputs p u Γ) : Components p u Γ := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  exact ⟨parts (d := fun i => (p i).program) u h.tests.toLengths r.1 r.2.1,r.2.2⟩

end DispatchRow.Plan

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def SplitReaders : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      DispatchRow.Plan.SplitInputs (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

theorem renderSplit (p : SplitReaders) : JobTape.ReadsObserved := by
  apply renderComponents
  intro α Γ y h l r hr g q views t m
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have u := prepare h r hr (fun i => (e i).same) t.toLengths
  exact DispatchRow.Plan.componentsOfSplit (fun i => schedule (y i) (r i) (q i))
    (fun i => stored (y i) (r i) (q i)) u (p y h l r hr g q views t m)

end JobTape


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
