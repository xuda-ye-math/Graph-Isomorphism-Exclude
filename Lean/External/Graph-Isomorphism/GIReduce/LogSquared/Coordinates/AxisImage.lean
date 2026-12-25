module

public import GIReduce.LogSquared.Coordinates.RefinedProduct
public import GIReduce.LogSquared.Coordinates.AxisSquare
public import GIReduce.LogSquared.Coordinates.SlotTensor

@[expose] public section

/-! # Ambient realization of a matrix on the fourth power of the representative -/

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


variable (i : C.activeSlots)

def imageMap : ActiveEnd C (first C i) →ₗ[N.powerBase.K]
    Matrix (Four N.ambientIndex) (Four N.ambientIndex) N.powerBase.K :=
  (LinearMap.toMatrixAlgEquiv N.ambientFourthBasis).toLinearEquiv.toLinearMap.comp
    ((onFourth (C.refinement.algebra (.inl i))).toLinearMap.comp
      (fourth N.powerBase.K (toFirst C i)).symm.conj.toLinearMap)

theorem imageMap_apply (T : ActiveEnd C (first C i)) :
    imageMap C i T =
      LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (onActive C i (bringBack C i T)) := rfl

theorem pull_square {E V W : Type} [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (u : W ≃ₗ[E] V) (A B : End E V) :
    pullBlock (TensorProduct.congr u u) (TensorProduct.map A B) =
      TensorProduct.map (pullBlock u A) (pullBlock u B) := by
  ext x y
  rfl

open TensorIndex
abbrev firstUnit (r s : Fin (SlotFrame.size C (first C i))) :=
  C.refinement.algebra (.inl i)
    (pullBlock (toFirst C i) (axisUnit (SlotFrame.display C (first C i)) r s))

abbrev firstMatrix (r s : Fin (SlotFrame.size C (first C i))) :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis (firstUnit C i r s)

end Physical

end GI.LogSquared.Coordinates.Native
end
