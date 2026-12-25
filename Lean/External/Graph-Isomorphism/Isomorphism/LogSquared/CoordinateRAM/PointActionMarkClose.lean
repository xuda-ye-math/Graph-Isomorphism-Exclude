module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkBoard
public import Isomorphism.LogSquared.CoordinateRAM.PointActionRetainedRead
public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleClose

@[expose] public section

/-! # Discharge the retained queries for the native ambient board -/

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

theorem sectionValue {K U W R : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] {C : SplitColumns K U W R}
    (p : C.Split) (T : W ≃ₗ[K] W) (r s : Fin C.size) :
    p.columns.quotientBasis.repr (T (p.columns.quotientBasis s)) r =
      C.quotientBasis.repr (T (C.quotientBasis s)) r := rfl

set_option maxHeartbeats 900000 in
theorem readLarge : LargeRead := by
  intro α Γ y h i hi _
  have w := selectedCoefficient h i hi
  intro g hg j hj r hr s hs
  -- Unfold the native board before comparing its dependent action types.
  delta ambientBoard at g hg
  delta Tape.board at g hg
  delta PointBoard.ofAtlas Native.PreSource.chartsAt Native.readAtlas Row.chosenAtlas Row.joint Row.φ at g hg
  delta largeValue id
  with_reducible_and_instances specialize w g hg j hj
  -- Keep the original indices for sectionValue, and compare the expanded
  -- generator lists only at the interface to the selected board.
  let r0 := r
  let s0 := s
  delta LargeWidth Tape.activeWidth SampleChart.localColumns SplitColumns.Split.columns
    SplitColumns.size SplitColumns.coords SplitColumns.image at w r s
  with_reducible_and_instances specialize w r s hr hs
  with_reducible_and_instances refine Word.congr w ?_
  intro b
  with_reducible_and_instances refine congrArg (Elimination.row (Coordinates.fromBasis (y b).D.scalarBasis).tests) ?_
  let p := Tape.oldSplit (y b).D (y b).covers (y b).main (i b) (j b).val
  have k := sectionValue p
  with_reducible_and_instances
    specialize k (internalMove (y b) (i b) (j b) ((branch (y b) (i b)).asActor (g b))) (r0 b) (s0 b)
  with_reducible_and_instances refine k.trans ?_
  with_reducible_and_instances rfl

theorem fixedCells : CellRead Retained := retainedEntries readLarge

theorem fromMoving (a : Scale) (p : MovingRead a) (q : SolverInputs) : JobTape.ReadsObserved :=
  renderByScale a p fixedCells q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
