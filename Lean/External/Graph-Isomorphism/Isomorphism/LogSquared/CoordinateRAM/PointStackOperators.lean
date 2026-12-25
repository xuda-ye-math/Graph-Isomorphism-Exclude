module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackRequests

@[expose] public section

/-! # Discharge ordered cyclic generation for both sides of each comparison -/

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

def OperatorInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      ForwardAction i q Γ ∧ RankRequests i q Γ ∧
        DispatchRow.Plan.AfterSpans (fun b => schedule (y b) (i b) (q b))
          (fun b => stored (y b) (i b) (q b)) Γ

theorem renderOperators (p : OperatorInputs) : JobTape.ReadsObserved := by
  apply renderMotions
  intro α Γ y h l r hr g q views t m
  have k := p y h l r hr g q views t m
  exact ⟨motions r q h hr g views t k.1 k.2.1,k.2.2⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
