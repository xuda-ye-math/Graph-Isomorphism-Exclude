module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkOperator

@[expose] public section

/-! # The realized lift induces the required linear map on the quotient -/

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

open PositionTape SampleChart
variable (y : ChiefJob) (i : Index y) (j : (frame y i).R.Big)
    (g : (branch y i).Actor)

abbrev internalMove :=
  ((frame y i).R.bigAction j).act
    ((frame y i).R.observedLetters ((branch y i).projected g) j)

abbrev restoredLift (u : y.D.slotFix j.val) :=
  liftedOperator y j.val u ((frame y i).width j) ((branch y i).restored g j)

theorem inducedMove (u : y.D.slotFix j.val)
    (hu : letterPerm y.D j.val ((frame y i).R.compressed j) u = (branch y i).restored g j)
    (v : Frame.FourthPower.Space y.N.powerBase.K (y.D.movingSpace j.val)) :
    (frame y i).R.projectAt j.val (restoredLift y i j g u v) =
      internalMove y i j g ((frame y i).R.projectAt j.val v) := by
  let R := (frame y i).R
  have w := R.observed_apply j.val (R.compressed j)
    (R.observedLetters ((branch y i).projected g) j) u hu v
  with_reducible_and_instances refine Eq.trans ?_ w.symm
  apply congrArg (R.projectAt j.val)
  unfold restoredLift liftedOperator
  exact apply_ite (fun A : Physical.ActiveEnd y.D j.val => A v)
    ((branch y i).restored g j = 1) 1 (SlotFrame.moved y.D j.val u).toLinearMap

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
