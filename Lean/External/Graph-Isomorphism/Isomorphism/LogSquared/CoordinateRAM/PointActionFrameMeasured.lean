module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameOperator

@[expose] public section

/-! # Supply the entire table of the transporter on the selected grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



open JobTape PointBoard
variable (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (t : ∀ b, stabilizerAt (y b) (i b))
    (ht : Scan.Table Γ (fun b => rowAct (y b) (i b) (t b)))

include h hi ht in
theorem measureBoth :
    TensorEntry.Bidirectional (fun b => (tensorGrid (y b) (i b) (g b)).active)
      (fun b => (tensorGrid (y b) (i b) (g b)).basis)
      (fun b => (tensorGrid (y b) (i b) (g b)).hl)
      (fun b => genuine (y b) (i b) (t b)) Γ (fun b => (y b).D.scalarBasis) := by
  refine ⟨h.data.scalarBasis (fun b => (y b).D), ?_, ?_,
    gridWidths h i hi readOldWidths g, nativePairs h i hi (selectUnits readOldUnits) g, ?_, ?_⟩
  · exact (dimension h i hi).congr fun b => (grid_rank (y b) (i b) (g b)).symm
  · exact (slotLength h).congr fun b => (grid_length (y b) (i b) (g b)).symm
  · intro β Δ u inc
    exact measureAction h i hi t ht inc
  · intro β Δ u inc
    exact measureInverse h i hi t ht inc

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
