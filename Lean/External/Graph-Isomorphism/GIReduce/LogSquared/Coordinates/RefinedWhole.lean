module

public import GIReduce.LogSquared.Coordinates.RefinedChoice
public import GIReduce.LogSquared.Coordinates.RefinedProduct
public import GIReduce.LogSquared.Coordinates.WholeGate

@[expose] public section

/-! # Use the identity on an uncompressed position without an extra line -/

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

theorem off_iff :
    (refined C c main).rows i = none ↔ ¬ refineSlot C (first C i) = true := by
  rw [← moving_iff C (orbits C) c main i]
  change (refined C c main).rows i = none ↔ ¬ ((refined C c main).rows i).isSome = true
  simp

theorem plain_preserves (hn : ¬ compress C i)
    (off : ¬ refineSlot C (first C i) = true) :
    preservesAt C c main r i 1 := by
  apply fromOld C c main r i _ ((off_iff C c main i).mpr off)
  have h := PreservesQuotient.four ((simpleSlots C).pieces i) (keys C c main r i)
    (fun _ => LinearMap.id) (fun j =>
      ⟨fun _ => rfl,fun v hv => (((simpleSlots C).optional i).no hn _ v).mp hv⟩)
  rw [PreservesQuotient.balanced,TensorProduct.map_id,TensorProduct.map_id] at h
  exact h

omit [Nontrivial N.V] [DecidableEq P] in
theorem whole_matrix :
    LinearMap.toMatrixAlgEquiv N.ambientFourthBasis (onActive C i 1) = 1 := by
  rw [onActive,map_one,map_one]

end Physical

end GI.LogSquared.Coordinates.Native
end
