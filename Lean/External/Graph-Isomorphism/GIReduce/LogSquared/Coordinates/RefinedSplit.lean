module

public import GIReduce.LogSquared.Coordinates.RefinedProduct

@[expose] public section

/-! # A section of the actual refined quotient from local projector identities -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)

variable (A : ∀ i, ActiveEnd C i)

theorem projector_matrix :
    LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (projector C c main r A) =
      (C.activeRows.map (fun i =>
        LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (onActive C i (A i)))).prod *
      (C.lineSlots.map (fun b => C.localMatrix b (spectral C c main r b))).prod := by
  rw [projector,map_mul,map_list_prod,map_list_prod,List.map_map,List.map_map]
  rfl

variable (h : ∀ i, preservesAt C c main r i (A i))
include h

theorem projector_preserves :
    PreservesQuotient (joinedColumns C c main (label C c main r)).q
      (projector C c main r A) := by
  let e := Diagonal.order (C.refined N.powerBase.K)
  let f := N.fourthExtension.trans e
  have p := PreservesQuotient.product (mixedPieces C c main) (label C c main r)
    (factors C c main r A) (preserves_factors C c main r A h)
  exact p.along f.toLinearMap f.injective (projector C c main r A)
    (projector_action C c main r A)

def displaySplit : (joinedColumns C c main (label C c main r)).Split where
  projector := projector C c main r A
  same := (projector_preserves C c main r A h).1
  zero := (projector_preserves C c main r A h).2

theorem display_block :
    (displaySplit C c main r A h).columns.block = projector C c main r A :=
  (displaySplit C c main r A h).block

end Physical

end GI.LogSquared.Coordinates.Native
end
