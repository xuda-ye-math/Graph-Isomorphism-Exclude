module

public import GIReduce.LogSquared.Coordinates.Minors

@[expose] public section

/-! # Read a selected fourth-power form on a displayed vector -/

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

variable (a : C.activeSlots) (f : refineSlot C a = true)
abbrev selectedTable := LineTable.refined (selectedLines C a c main f).property
  (SlotFrame.complete C a)

theorem selectedLength :
    (selectedTable C c main a f).forms.length = (selectedLines C a c main f).val.length :=
  List.length_map _

abbrev trialVector (x : Fin ((C.activeDegree a)^4)) :=
  (SlotFrame.tensorRows C a).get
    (x.cast (SlotFrame.length C a).symm)

abbrev trialForm (j : Fin (selectedLines C a c main f).val.length) :=
  pairing N.powerBase.K (C.movingSpace a) ((selectedLines C a c main f).val.get j)

private theorem mapGet {U W : Type} (l : List U) (e : U → W) (j : Fin l.length) :
    (l.map e).get (j.cast (List.length_map e).symm) = e (l.get j) := by simp

theorem trialForm_eq (j : Fin (selectedLines C a c main f).val.length) :
    (selectedTable C c main a f).read (j.cast (selectedLength C c main a f).symm) =
      trialForm C c main a f j :=
  mapGet (selectedLines C a c main f).val (pairing N.powerBase.K (C.movingSpace a)) j

theorem vectorCover (v : Fourth N.powerBase.K (C.movingSpace a))
    (hv : v ∈ (selectedTable C c main a f).vectors) :
    ∃ x, trialVector C a x = v := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hv
  exact ⟨k.cast (SlotFrame.length C a),rfl⟩

end Physical

end GI.LogSquared.Coordinates.Native
end
