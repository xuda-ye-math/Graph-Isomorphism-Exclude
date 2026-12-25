module

public import GIReduce.LogSquared.Coordinates.NativeOrbit
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Coordinates

@[expose] public section

/-!
# The refined family on the original affine frame
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

omit [DecidableEq P] in
include C in
theorem original_dimension :
    finrank N.powerBase.K (N.powerBase.K ⊗[N.powerBase.K] N.V) = N.action.weight := by
  rw [finrank_baseChange,N.powerBase_dimension (N.commutant_field C.simple C.positive)]

omit [DecidableEq P] in
include C in
theorem positive :
    0 < finrank N.powerBase.K (N.powerBase.K ⊗[N.powerBase.K] N.V) := by
  rw [original_dimension C]
  exact N.action.weight_pos (N.commutant_field C.simple C.positive)

abbrev refined := moving C (orbits C) c main

abbrev joined :=
  let _ := C.fieldEquality
  (refined C c main).joined C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K)) (positive C)

theorem bounds :
    let A := joined C c main
    Fintype.card A.I ≤ N.action.weight ^ (132+widthPower) ∧
    (∑ i, finrank N.powerBase.K (A.W i)) ≤ N.action.weight ^ (132+widthPower+4) ∧
    Fintype.card (A.I × A.I) ≤ N.action.weight ^ ((132+widthPower)*2) := by
  let _ := C.fieldEquality
  have h := (refined C c main).joined_bounds C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K)) (positive C)
  rw [original_dimension C] at h
  exact h

end Native
end

end GI.LogSquared.Coordinates

