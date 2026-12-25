module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkDescent

@[expose] public section

/-! # Assemble the realized fourth-power table for the chosen branch -/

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

open PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b))
    (j : ∀ b, (frame (y b) (i b)).R.Big)
    (hj : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (j b).val))
    (g : ∀ b, (branch (y b) (i b)).Actor)

def ReadsMarks (Γ : Formula.Context α) (y : α → ChiefJob) (i : ∀ b, Index (y b))
    (g : ∀ b, (branch (y b) (i b)).Actor) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ s : ∀ b, (frame (y (e b)) (i (e b))).Row,
    Num Δ (fun b => ((branch (y (e b)) (i (e b))).board.numberAt (s b)).val) →
    Num Δ (fun b => ((branch (y (e b)) (i (e b))).board.numberAt
      ((g (e b)).val.outer (s b))).val)

set_option maxHeartbeats 600000 in
include h hj in
theorem readRestoredLift (hi : Num Γ (fun b => (i b).val)) (hg : ReadsMarks Γ y i g) :
    ∃ u : ∀ b, (y b).D.slotFix (j b).val,
      (∀ b, letterPerm (y b).D (j b).val ((frame (y b) (i b)).R.compressed (j b)) (u b) =
        (branch (y b) (i b)).restored (g b) (j b)) ∧
      Spectral.Table Γ (fun b => (y b).D.scalarBasis)
        (fun b => List.finRange (SlotFrame.extent (y b).D (j b).val))
        (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (j b).val)
          (restoredLift (y b) (i b) (j b) (g b) (u b))) := by
  let a := fun b => (j b).val
  let hc := fun b => (frame (y b) (i b)).R.compressed (j b)
  have n := letterCount (layers h) a hj h.degree hc
  have t : Scan.Table Γ (k := fun b => (frame (y b) (i b)).width (j b))
      (fun b => (branch (y b) (i b)).restored (g b) (j b)) := by
    unfold ReadsMarks at hg
    with_reducible_and_instances
      exact Branch.fromRanks (b := fun b => branch (y b) (i b))
        (selection h i hi).positions g hg j hj n
  obtain ⟨u,hu,e⟩ := realizeMark h i j hj g t
  refine ⟨u,e,?_⟩
  with_reducible_and_instances
    exact SampleChart.liftedTable h a hj u hu _ n _ t

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
