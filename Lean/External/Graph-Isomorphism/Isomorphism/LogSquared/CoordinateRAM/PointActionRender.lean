module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionInstall

@[expose] public section

/-! # Reduce execution of the scheduled comparison to the tensor action and solver calls -/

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


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
def SolverInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, LinePair (y b) (i b),
      SampleChart.Views Γ i q →
      PointBoard.CoverTests Γ (fun b => (delivery (y b) (i b) (q b)).board) →
      PermList Γ (fun b => (delivery (y b) (i b) (q b)).board.rawMoves) →
      RankRequests i q Γ ∧
        DispatchRow.Plan.AfterSpans (fun b => schedule (y b) (i b) (q b))
          (fun b => stored (y b) (i b) (q b)) Γ

theorem renderTensor (read : ReadsTensor) (p : SolverInputs) : JobTape.ReadsObserved := by
  apply renderOperators
  intro α Γ y h l r hr g q views t m
  exact ⟨forwardFromTensor r q read h hr g t,p y h l r hr g q views t m⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
