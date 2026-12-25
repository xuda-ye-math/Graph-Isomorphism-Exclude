module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRowInputs

@[expose] public section

/-! # Install the paid frame scan in the concrete ordinary solver -/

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

def RowInputs (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadSpans (d := fun i => (p i).program) u Γ ∧
    ReadRows (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ


theorem splitOfRows (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (s : Sizes Γ (fun i => (d i).board)) (width : Num Γ w) (room : JobTape.Room Γ w)
    (price : Num Γ (fun i => GI.LogSquared.Positions.Mixed.Chart.rowCap (d i).board.u (w i)))
    (v : RowInputs p u Γ) : SplitInputs p u Γ := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  unfold RowInputs at v
  unfold SplitInputs
  refine ⟨v.1,?_,v.2.2⟩
  with_reducible_and_instances
    exact prefixesFromRows (x := fun i => (d i).board) (r := w)
      (d := fun i => (p i).program) u h.tests s h.room width room price v.2.1

end DispatchRow.Plan

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def RowReaders : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      DispatchRow.Plan.RowInputs (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

theorem renderRows (p : RowReaders) : JobTape.ReadsObserved := by
  apply renderSplit
  intro α Γ y h l r hr g q views t m
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have u := prepare h r hr (fun i => (e i).same) t.toLengths
  have s := sizes h r hr (fun i => (e i).same) u.tests
  have price := (rowPrice h r).congr (fun i =>
    congrArg (fun a : PointBoard => GI.LogSquared.Positions.Mixed.Chart.rowCap a.u (width (y i)))
      (e i).same)
  exact DispatchRow.Plan.splitOfRows (fun i => schedule (y i) (r i) (q i))
    (fun i => stored (y i) (r i) (q i)) u s (widthRead h) (squareRoom h) price
    (p y h l r hr g q views t m)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
