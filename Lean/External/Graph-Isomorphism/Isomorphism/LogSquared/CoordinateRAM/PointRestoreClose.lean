module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreServices
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepDone

@[expose] public section

/-! # Recover the scheduled chart response from two remaining services -/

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
open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (r : ∀ i, Index (y i)) (hr : Num Γ (fun i => (r i).val))


open FramePlay

theorem actualTensor : ReadsTensor :=
  tensor_scaled (scaled_of_queries chosenScale
    (scaledLocalQueries chosenScale (scaleFromCells chosenScale
      (readMoving (bothFrames (includeWidths (includeConjugation stepInputs)))) fixedCells)))

theorem fromRankAndLight (b : RankAndLight) : JobTape.ReadsObserved :=
  fromSolver (withCorrections actualTensor b)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
