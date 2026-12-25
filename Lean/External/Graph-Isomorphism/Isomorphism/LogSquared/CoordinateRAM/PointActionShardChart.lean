module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepInstall
public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardSection

@[expose] public section

/-! # The signed row and the normalized action on its original quotient -/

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

open RowPoints
variable (y : ChiefJob) (i : Index y) (z : ShardAt y i)

abbrev ShardRow := Fin (cellCount y i (.inl z))

abbrev shardElement (k : ShardRow y i z) :=
  (Tape.blockListAt y.D y.covers y.main (atRow y i) (.inl z)).get k

abbrev shardPerm (k : ShardRow y i z) :=
  ((frame y i).R.recoverLetters z.val.val z.property (shardElement y i z k)).val

abbrev shardAction (k : ShardRow y i z) :=
  ((frame y i).R.observed z.val.val z.property).act (shardElement y i z k)

abbrev shardLift (k : ShardRow y i z) (u : y.D.slotFix z.val.val) :=
  SampleChart.liftedOperator y z.val.val u (Physical.count y.D z.val.val z.property)
    (shardPerm y i z k)

theorem shardDescent (k : ShardRow y i z) (u : y.D.slotFix z.val.val)
    (hu : letterPerm y.D z.val.val z.property u = shardPerm y i z k)
    (v : Frame.FourthPower.Space y.N.powerBase.K (y.D.movingSpace z.val.val)) :
    (frame y i).R.projectAt z.val.val (shardLift y i z k u v) =
      shardAction y i z k ((frame y i).R.projectAt z.val.val v) := by
  have w := (frame y i).R.observed_apply z.val.val z.property (shardElement y i z k) u hu v
  with_reducible_and_instances refine Eq.trans ?_ w.symm
  apply congrArg ((frame y i).R.projectAt z.val.val)
  unfold shardLift SampleChart.liftedOperator
  exact apply_ite (fun A : Physical.ActiveEnd y.D z.val.val => A v)
    (shardPerm y i z k = 1) 1 (SlotFrame.moved y.D z.val.val u).toLinearMap

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
