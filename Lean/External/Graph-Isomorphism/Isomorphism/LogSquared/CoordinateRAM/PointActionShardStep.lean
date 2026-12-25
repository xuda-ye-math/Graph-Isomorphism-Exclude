module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepPort
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepMatch
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepSigned
public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardLift

@[expose] public section

/-! # Descend the signed row at the underlying slot -/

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


open GI.Vector.Coordinates
variable (v : ChiefJob) (i : Index v) (z : ShardAt v i) (k : Fin (cellCount v i (.inl z)))

theorem shard_step (g : v.D.slotFix z.val.val)
    (hg : letterPerm v.D z.val.val z.property g = shardPerm v i z k) :
    Descends v i (baseSlot v i (.inl z)) (shardLift v i z k g) (actionAt v i (.inl z) k) := by
  have e := shardDescent v i z k g hg
  dsimp only [Descends, actionAt, cellMap, frame, Tape.input, baseSlot, Tape.shard_eq,
    Row.onBlock, shardAction, shardElement] at e ⊢
  with_reducible_and_instances exact e

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
