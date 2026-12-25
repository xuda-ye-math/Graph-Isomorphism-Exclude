module

public import GIReduce.LogSquared.Coordinates.CopiedBlock

@[expose] public section

/-! # Select the representative covector using the last digit of this row -/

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


open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
variable (i : C.activeSlots)

abbrev toFirst : C.movingSpace i ≃ₗ[N.powerBase.K] C.movingSpace (first C i) :=
  Representatives.identify (M := C.movingSystem) (O := orbits C) i ((orbits C).kind i) rfl

abbrev bringBack (T : ActiveEnd C (first C i)) : ActiveEnd C i :=
  pullBlock (fourth N.powerBase.K (toFirst C i)) T

variable (hf : refineSlot C (first C i) = true)

abbrev extraList := (selectedLines C (first C i) c main hf).val

abbrev extraForm (j : Fin (extraList C c main i hf).length) :=
  pairing N.powerBase.K (C.movingSpace (first C i)) ((extraList C c main i hf).get j)

set_option maxHeartbeats 900000 in
theorem extraProjector :
    ∃ j : Fin (extraList C c main i hf).length, j.val = (lineIndex C c main r i).val ∧
      extraForm C c main i hf j ≠ 0 ∧
      ∀ T : ActiveEnd C (first C i), PreservesQuotient (extraForm C c main i hf j) T →
        preservesAt C c main r i (bringBack C i T) := by
  let _ := C.fieldEquality
  let O := orbits C
  let B := representatives C O c main
  let a := O.kind i
  have ha : useLines C O a := hf
  have e : (refined C c main).rows i =
      some (LineTable.copy (toFirst C i) (B.good a ha) (B.spans a ha)) := by
    change B.table i = _
    exact (B.table_eq i a rfl).trans (dite_eq_left ha)
  let _ := finrank_pos_iff.mp ((simpleSlots C).positive i)
  let _ : Nontrivial (Space N.powerBase.K (C.movingSpace i)) :=
    finrank_pos_iff.mp (by rw [FourthPower.dimension]; exact pow_pos ((simpleSlots C).positive i) _)
  obtain ⟨j,hj,hn,h⟩ := pairedDigit (toFirst C i) (B.good a ha) (B.spans a ha)
    (D := (refined C c main).rows i) (Combine.inhabited _) (lineIndex C c main r i) e
  refine ⟨j,hj,hn,fun T ht => ?_⟩
  exact fromExtra C c main r i _ ((moving_iff C O c main i).mpr hf) (h T ht)

end Physical

end GI.LogSquared.Coordinates.Native
end
