module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardClose
public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeClose

@[expose] public section

/-! # Install all action entries on both types of blocks -/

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

theorem localCells : LocalCells := byChart readShards readWhole

theorem stepInputs : StepInputs := includeLocal localCells

theorem fromSolver (s : SolverInputs) : JobTape.ReadsObserved := fromSteps stepInputs s

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
