module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldWidths

@[expose] public section

/-! # Represent a unit at its own active slot without orbit transport -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [DecidableEq P]
    (i : C.activeSlots)
open Module GI.Vector.Coordinates GI.Vector.Affine.Frame Native.Physical


open GI.Vector.Coordinates.Decompose.Effective TensorIndex FourthPower
open scoped Kronecker

abbrev directMap : ActiveEnd C i →ₗ[N.powerBase.K]
    Matrix (Four N.ambientIndex) (Four N.ambientIndex) N.powerBase.K :=
  (LinearMap.toMatrixAlgEquiv N.ambientFourthBasis).toLinearEquiv.toLinearMap.comp
    (onFourth (C.refinement.algebra (.inl i))).toLinearMap

abbrev axisMatrix (j k : Fin (SlotFrame.size C i)) :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis
    (C.refinement.algebra (.inl i) (baseUnit C i j k))

abbrev pairAxis (j k : Fin (SlotFrame.width C i)) :=
  axisMatrix C i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 ⊗ₖ
    axisMatrix C i (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2

theorem direct_axis (j k : Fin (SlotFrame.extent C i)) :
    directMap C i (axisUnit (SlotFrame.tensorBasis C i) j k) =
      pairAxis C i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 ⊗ₖ
      pairAxis C i (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2 := by
  change LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (onActive C i _) = _
  simp only [SlotFrame.tensorBasis,axis_square,onActive,onFourth_apply,Frame.ambientFourthBasis,
    fourBasis,Spectrum.tensor_matrix,pairAxis,axisMatrix,baseUnit]

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
