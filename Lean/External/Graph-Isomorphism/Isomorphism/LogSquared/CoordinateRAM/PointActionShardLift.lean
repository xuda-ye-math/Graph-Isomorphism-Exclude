module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionShardRank

@[expose] public section

/-! # Lift the signed row through the measured slot stabilizer -/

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
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (z : ∀ b, ShardAt (y b) (i b))
    (hz : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (z b).val.val))
    (k : ∀ b, ShardRow (y b) (i b) (z b)) (hk : Num Γ (fun b => (k b).val))

include h hi hz hk in
theorem shardLiftTable :
    ∃ u : ∀ b, (y b).D.slotFix (z b).val.val,
      (∀ b, letterPerm (y b).D (z b).val.val (z b).property (u b) =
        shardPerm (y b) (i b) (z b) (k b)) ∧
      Spectral.Table Γ (fun b => (y b).D.scalarBasis)
        (fun b => List.finRange (SlotFrame.extent (y b).D (z b).val.val))
        (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (z b).val.val)
          (shardLift (y b) (i b) (z b) (k b) (u b))) := by
  let a := fun b => (z b).val.val
  have c := fun b => (z b).property
  have n := letterCount (layers h) a hz h.degree c
  have t := shardTable h i hi z hz k hk
  have m := fun b => (rankedRow i b).observed_lift (a b) (c b)
    (shardElement (y b) (i b) (z b) (k b))
  obtain ⟨u,hu,e⟩ := liftAlphabet h a hz c n (alphabet h a hz c) _ t m
  refine ⟨u,e,?_⟩
  with_reducible_and_instances exact SampleChart.liftedTable h a hz u hu _ n _ t

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
