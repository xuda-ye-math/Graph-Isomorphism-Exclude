module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockChildren

@[expose] public section

/-! # Install local stabilizer tests from actual ranked matrix tables -/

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

def ChildInputs (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadSpans (d := fun i => (p i).program) u Γ ∧
    ReadChildren (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ


theorem rowsOfChildren (h : JobTape.PreparedRow Γ (fun i => (d i).board) w)
    (s : Sizes Γ (fun i => (d i).board)) (t : FixedLetters Γ (fun i => (d i).board))
    (v : ChildInputs p u Γ) : RowInputs p u Γ := by
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  unfold ChildInputs at v
  unfold RowInputs
  refine ⟨v.1,?_,v.2.2⟩
  with_reducible_and_instances
    exact rowsFromChildren (x := fun i => (d i).board) (r := w)
      (d := fun i => (p i).program) u h.tests s t v.2.1

end DispatchRow.Plan

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def ChildReaders : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      DispatchRow.Plan.ChildInputs (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

def LocalMatrices : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PointBoard.MatrixTests Γ (fun b => (branch (y b) (i b)).board)

theorem renderChildren (f : LocalMatrices) (p : ChildReaders) : JobTape.ReadsObserved := by
  apply renderRows
  intro α Γ y h l r hr g q views t m
  have e := fun i => linked (y i) (r i) (q i)
  unfold MatchesRow at e
  have u := prepare h r hr (fun i => (e i).same) t.toLengths
  have s := sizes h r hr (fun i => (e i).same) u.tests
  have a : PointBoard.MatrixTests Γ (fun i => (delivery (y i) (r i) (q i)).board) := by
    rw [← funext (fun i => (e i).same)]
    exact f y h r hr
  exact DispatchRow.Plan.rowsOfChildren (fun i => schedule (y i) (r i) (q i))
    (fun i => stored (y i) (r i) (q i)) u s (a.letters t) (p y h l r hr g q views t m)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
