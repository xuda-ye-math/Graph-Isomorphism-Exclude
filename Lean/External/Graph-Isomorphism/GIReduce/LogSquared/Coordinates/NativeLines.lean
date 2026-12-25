module

public import GIReduce.LogSquared.Coordinates.SelectedLines

@[expose] public section

/-!
# The fourth-power choice on the actual uncompressed chief slot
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

variable [Nontrivial N.V] [DecidableEq P]

theorem lines (c : CoverFacts) (main : GI.CFSG) (h : refineSlot C i = true) :
    ∃ s, FourthLines (fixed C i).toProjectiveRight s :=
  ⟨(selectedLines C i c main h).val,(selectedLines C i c main h).property⟩

end Native
end

end GI.LogSquared.Coordinates
