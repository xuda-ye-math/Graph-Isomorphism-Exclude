module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepAlign
public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardStep

@[expose] public section

/-! # Read the compressed block at each requested cell -/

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


open GI.Vector.Coordinates RowPoints
set_option maxRecDepth 3000 in
set_option maxHeartbeats 950000 in
theorem readShards : ShardCells := by
  intro α Γ y h i hi z
  unfold ReadAt
  intro ha k hk r hr s hs
  have hz : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (z b).val.val) := by
    obtain ⟨j,hj,he⟩ := ha
    refine ⟨j,hj,fun b => (he b).trans ?_⟩
    exact Tape.shard_eq (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (z b)
  obtain ⟨u,hu,ht⟩ := shardLiftTable h i hi z hz k hk
  have q := alignTable (y := y) (fun b => baseSlot (y b) (i b) (.inl (z b)))
    (fun b => (z b).val.val)
    (fun b => Tape.shard_eq (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (z b))
    (fun b => shardLift (y b) (i b) (z b) (k b) (u b)) ht
  refine cellByLift h i hi (fun b => .inl (z b)) ha k _ q ?_ r s hr hs
  intro b
  exact shard_step (y b) (i b) (z b) (k b) (u b) (hu b)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
