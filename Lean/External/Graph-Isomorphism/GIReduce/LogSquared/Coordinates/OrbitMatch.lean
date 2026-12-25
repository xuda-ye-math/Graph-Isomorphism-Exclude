module

public import GIReduce.LogSquared.Coordinates.OrbitDigits

@[expose] public section

/-! # One stationary transition decides a selected line comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.Vector.Coordinates.SlotOrbit

set_option maxHeartbeats 1100000 in
theorem selected_test (r s : Row C c main) (g : N.G) (a : C.activeSlots)
    (hf : refineSlot C (first C a) = true) :
    moves C c main r s g a ↔ lineAction C c main (first C a) hf (stepAt C g a)
      (lineIndex C c main r (C.activePerm g a)).val (lineIndex C c main s a).val := by
  let O := orbits C
  let B := representatives C O c main
  let j := O.kind a
  have hj : useLines C O j := hf
  have ha : ¬compress C a := by
    have h := ((refine_iff C _).mp hf).1
    unfold first at h
    rw [← O.kind_target,stable] at h
    exact h
  let _ := C.fieldEquality
  refine Iff.trans (extra_test C c main r s g a ha) ?_
  have rowsAt (x : C.activeSlots) (hx : O.kind x = j) :
      (refined C c main).rows x =
        some (LineTable.copy (Representatives.identify (M := C.movingSystem) (O := O) x j hx)
          (B.good j hj) (B.spans j hj)) := by
    change B.table x = _
    exact (B.table_eq x j hx).trans (dite_eq_left hj)
  refine Iff.trans (selectDigits _ _ _ _ _ (rowsAt _ (O.kind_stable g a)) (rowsAt a rfl)) ?_
  obtain ⟨u,hu⟩ := transition_factor C.movingSystem O id (fun _ _ => rfl)
    (identity C O) (stationaryAction C O) (stationary C O) g a
  refine copyTest (B.good j hj) (B.spans j hj) _ _ _ (stepAt C g a) u.val ?_ _ _
  intro z
  let v : ∀ i, C.movingSpace i := Function.update (fun _ => 0) (C.activePerm g a) z
  have hv : v (C.activePerm g a) = z := Function.update_self ..
  rw [← hv]
  exact hu v

end Physical

end GI.LogSquared.Coordinates.Native
end
