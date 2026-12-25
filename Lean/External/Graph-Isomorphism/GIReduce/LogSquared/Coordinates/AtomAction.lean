module

public import GIReduce.LogSquared.Coordinates.AtomMask

@[expose] public section

/-! # Read the inverse action using the transport convention -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


open GI.Vector.Coordinates

namespace Row
variable {C} (R : Row C) (g : R.group)
    (a : C.activeSlots) (hc : compress C a) (hf : C.activePerm g.val a = a)

abbrev localAction :=
  R.stationary a hc ⟨g,(SlotOrbit.mem_fix R.perm a g).mpr hf⟩

theorem local_inverse :
    (R.localAction g a hc hf).val⁻¹ = letterMove C g.val a a hf hc hc :=
  (letterMove_stabilizer C a hc (SlotOrbit.up C.activePerm R.group a
    ⟨g,(SlotOrbit.mem_fix R.perm a g).mpr hf⟩)).symm

end Row

end GI.LogSquared.Coordinates.Native
end
