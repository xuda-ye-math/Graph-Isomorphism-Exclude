module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackMotionCalls

@[expose] public section

/-! # Reduce every heavy request to forward actions and the equal-rank solver -/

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
open PointBoard PointBoard.BranchPlan

variable {y : α → ChiefJob} (r : ∀ i, Index (y i)) (q : ∀ i, LinePair (y i) (r i))

def MotionCalls (Γ : Formula.Context α) : Prop :=
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  StackRead.Motions (d := fun i => (schedule (y i) (r i) (q i)).program)
    (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
    (fun i => setup (y i) (r i) (q i)) Γ

theorem fromMotions (h : ChartData Γ y) (v : SampleChart.Views Γ r q)
    (k : MotionCalls r q Γ) : RowCalls r q Γ := by
  let _ : ∀ i, Fintype (delivery (y i) (r i) (q i)).board.I :=
    fun i => (schedule (y i) (r i) (q i)).types
  unfold MotionCalls at k
  unfold RowCalls
  with_reducible_and_instances
    exact StackRead.shifted (d := fun i => (schedule (y i) (r i) (q i)).program)
      (u := fun i => stored (y i) (r i) (q i)) (w := fun i => work (y i) (r i) (q i))
      (fun i => setup (y i) (r i) (q i)) (arithmetic r q h v) k

def MotionInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      MotionCalls i q Γ ∧ DispatchRow.Plan.AfterSpans (fun b => schedule (y b) (i b) (q b))
        (fun b => stored (y b) (i b) (q b)) Γ

theorem renderMotions (p : MotionInputs) : JobTape.ReadsObserved := by
  apply renderShifted
  intro α Γ y h l r hr g q views t m
  have k := p y h l r hr g q views t m
  exact ⟨fromMotions r q h views k.1,k.2⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
