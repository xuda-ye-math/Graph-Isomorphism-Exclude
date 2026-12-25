module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionNativeGrid

@[expose] public section

/-! # Use exactly the native encoding for the input and output of the product grid -/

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

variable (y : ChiefJob) (r : Index y) (g : Tape.Element (ambientBoard y r)) (v : rowSpace y r)

theorem grid_input :
    SampleChart.encode y r v = restrictedRow y.D.scalarBasis (tensorGrid y r g).basis v :=
  sample_eq y r v

theorem grid_output :
    SampleChart.encode y r (ambientOperator y r g v) =
      restrictedRow y.D.scalarBasis (tensorGrid y r g).basis ((tensorGrid y r g).act v) := by
  apply (grid_input y r g (ambientOperator y r g v)).trans
  exact congrArg (restrictedRow y.D.scalarBasis (tensorGrid y r g).basis) (grid_act y r g v)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
