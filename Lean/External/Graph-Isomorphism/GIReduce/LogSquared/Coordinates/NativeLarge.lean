module

public import GIReduce.LogSquared.Coordinates.NativeRetained
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Checks

@[expose] public section

/-!
# The retained letter comparison before restricting to the branch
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

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)


abbrev sumIndex := Equiv.refl (C.activeSlots ⊕ C.otherSlots)

abbrev atLarge (j : (original C c main a).Big) :=
  ((original C c main a).bigAction j).reframe (identify C j.val c main a
    ((refined C c main).keep j.val ((original C c main a).compressed j)))

set_option maxHeartbeats 600000 in
theorem large_agrees :
    SlotSplit.Fixed (π := (original C c main a).perm)
      (motion C c main a) (original C c main a).split (sumIndex C)
      (original C c main a).labels (original C c main a).J (original C c main a).q (atLarge C c main a) :=
  fun j g => kept_move C j.val c main a ((original C c main a).bigAction j)
    ((refined C c main).keep j.val ((original C c main a).compressed j))
    g _ ((original C c main a).observed_factor j.val ((original C c main a).compressed j) g)

end Native
end

end GI.LogSquared.Coordinates

