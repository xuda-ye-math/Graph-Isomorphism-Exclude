module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepClose
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepSplit

@[expose] public section

/-! # Compose the two kinds of local action with frame recovery -/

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

theorem byChart (p : ShardCells) (q : WholeCells) : LocalCells := by
  intro α Γ y h i hi a ha
  have t := (selection h i hi).blockList.slot a ha
  have f := splitAt p q h i hi a
  unfold ReadAt at f
  with_reducible_and_instances exact f t

theorem fromCharts (p : ShardCells) (q : WholeCells) (s : SolverInputs) : JobTape.ReadsObserved :=
  fromLocal (byChart p q) s

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
