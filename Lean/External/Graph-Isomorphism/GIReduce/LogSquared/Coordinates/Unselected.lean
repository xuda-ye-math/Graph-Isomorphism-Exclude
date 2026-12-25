module

public import GIReduce.LogSquared.Coordinates.SubsetMove

@[expose] public section

/-! # An uncompressed slot without a fourth-power list has no labels to compare -/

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


abbrev first (i : C.activeSlots) := (orbits C).embed ((orbits C).kind i)

omit [Nontrivial N.V] in
theorem firstPlain (i : C.activeSlots) (h : ¬compress C i) : ¬compress C (first C i) := by
  unfold first
  rw [← (orbits C).kind_target,stable]
  exact h

theorem unselected (r s : Row C c main) (g : N.G) (i : C.activeSlots)
    (hi : ¬compress C i) (hf : ¬refineSlot C (first C i) = true) : moves C c main r s g i := by
  apply Prod.ext
  · let L := row C c main (label C c main r)
    let R := row C c main (label C c main s)
    exact ((simpleSlots C).point_test L.label R.label g i).mpr (fun h => (hi h).elim)
  let _ := C.fieldEquality
  have none : (refined C c main).rows i = Option.none := by
    apply Option.not_isSome_iff_eq_none.mp
    exact fun h => hf ((moving_iff C (orbits C) c main i).mp h)
  have hs : Subsingleton (choice ((refined C c main).rows i)).I := by
    rw [none]
    change Subsingleton Unit
    infer_instance
  exact hs.elim _ _

end Physical

end GI.LogSquared.Coordinates.Native
end
