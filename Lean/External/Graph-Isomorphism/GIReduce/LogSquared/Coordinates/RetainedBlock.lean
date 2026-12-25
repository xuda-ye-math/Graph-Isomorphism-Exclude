module

public import GIReduce.LogSquared.Coordinates.RetainedKernel

@[expose] public section

/-! # The four actual subset digits give the compressed block in ambient coordinates -/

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


variable (i : C.activeSlots) (hi : compress C i)
open scoped Kronecker

def retainedBlock : ActiveEnd C i :=
  PreservesQuotient.balanced (oneFactor C c main r i hi)

theorem retained_preserves :
    preservesAt C c main r i (retainedBlock C c main r i hi) := by
  apply fromOld C c main r i _ ((refined C c main).keep i hi)
  exact PreservesQuotient.four _ _ _ (fun k =>
    (retainedProjector C c main r i hi k).choose_spec.2)

abbrev representedFactor (k : Fin 4) :=
  C.refinement.algebra (.inl i) (oneFactor C c main r i hi k)

abbrev factorMatrix (k : Fin 4) :=
  LinearMap.toMatrixAlgEquiv N.ambientBasis (representedFactor C c main r i hi k)

theorem retained_matrix :
    let T := factorMatrix C c main r i hi
    LinearMap.toMatrixAlgEquiv N.ambientFourthBasis
      (onActive C i (retainedBlock C c main r i hi)) = (T 0 ⊗ₖ T 1) ⊗ₖ (T 2 ⊗ₖ T 3) := by
  simp only [onActive,retainedBlock,PreservesQuotient.balanced,onFourth_apply,
    Frame.ambientFourthBasis,factorMatrix,representedFactor,fourBasis,Spectrum.tensor_matrix]

end Physical

end GI.LogSquared.Coordinates.Native
end
