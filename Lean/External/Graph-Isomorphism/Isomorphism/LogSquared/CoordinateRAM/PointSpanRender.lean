module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanJobs

@[expose] public section

/-! # Leave only heavy-product execution, light replies and corrections at a native row -/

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

def AfterSpans (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
  ReadChildren (d := fun i => (p i).program) u Γ ∧
    ReadsCorrection (fun i => (p i).program) Γ

theorem attachSpans (h :
    let _ : ∀ i, Fintype (d i).board.I := fun i => (p i).types
    ReadSpans (d := fun i => (p i).program) u Γ)
    (b : AfterSpans p u Γ) : ChildInputs p u Γ :=
  ⟨h,b⟩

end DispatchRow.Plan

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical

namespace JobTape

def ProductInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      ProductReaders i q Γ ∧ DispatchRow.Plan.AfterSpans (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

theorem renderProducts (p : ProductInputs) : JobTape.ReadsObserved := by
  apply renderLight
  intro α Γ y h l r hr g q views t m
  have k := p y h l r hr g q views t m
  with_reducible_and_instances
    exact DispatchRow.Plan.attachSpans (fun i => schedule (y i) (r i) (q i))
      (fun i => stored (y i) (r i) (q i)) (deliverySpans r q h hr g t k.1) k.2

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
