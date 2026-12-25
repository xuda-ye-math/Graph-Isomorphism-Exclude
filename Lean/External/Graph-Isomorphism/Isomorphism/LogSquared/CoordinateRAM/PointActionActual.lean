module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionEvaluator

@[expose] public section

/-! # Identify the actual operator on the native tensor product -/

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

variable (y : ChiefJob) (r : Index y)

def actual : Tape.Element (ambientBoard y r) → rowSpace y r → rowSpace y r := by
  unfold ambientBoard rowSpace family
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  with_reducible_and_instances exact Tape.evaluateScheme y.D y.covers y.main (atRow y r) (slots y)

theorem operator_eq : ambientOperator y r = actual y r := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  dsimp only [ambientOperator,actual,id,ambientBoard,rowSpace,family]
  with_reducible_and_instances exact Tape.evaluateScheme_eq y.D y.covers y.main (atRow y r) (slots y)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
