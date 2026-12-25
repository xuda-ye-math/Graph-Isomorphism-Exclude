module

public import GIReduce.LogSquared.Coordinates.Absolute
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Extension

@[expose] public section

/-!
# The normalized action at the original moving slot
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

variable [Nontrivial N.V]

def fixed : Normalized N.powerBase.K (C.slotFix i) (C.movingSpace i) where
  toProjectiveRight := C.fixedAction i
  one x := by
    classical
    let v : ∀ a, C.movingSpace a := Function.update (fun _ => 0) i x
    have hv : v i = x := Function.update_self ..
    rw [← hv]
    exact (C.movingSystem.atSlot_apply i 1 v).trans (C.movingSystem.one i v)

end Native
end

end GI.LogSquared.Coordinates
