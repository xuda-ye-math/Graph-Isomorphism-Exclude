module

public import GIReduce.LogSquared.Coordinates.AxisImage

@[expose] public section

/-! # The represented fourth-power matrix unit in the fixed ambient basis -/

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


open TensorIndex
open scoped Kronecker
variable (i : C.activeSlots)

abbrev pairMatrix (r s : Fin (SlotFrame.width C (first C i))) :=
  firstMatrix C i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 ⊗ₖ
  firstMatrix C i (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2

theorem image_axis (r s : Fin (SlotFrame.extent C (first C i))) :
    imageMap C i (axisUnit (SlotFrame.tensorBasis C (first C i)) r s) =
      pairMatrix C i (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 ⊗ₖ
      pairMatrix C i (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 := by
  rw [imageMap_apply]
  simp only [SlotFrame.tensorBasis,axis_square,bringBack,GI.Vector.Coordinates.fourth,
    pull_square,onActive,onFourth_apply,Frame.ambientFourthBasis,fourBasis,
    Spectrum.tensor_matrix,pairMatrix,firstMatrix,firstUnit]

end Physical

end GI.LogSquared.Coordinates.Native
end
