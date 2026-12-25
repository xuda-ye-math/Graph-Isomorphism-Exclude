module

public import GIReduce.LogSquared.Coordinates.NativeMotion

@[expose] public section

/-!
# Transport of the stationary comparison to the refined tensor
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


variable (hi : (refined C c main).rows i = none)
    {G : Type} [Group G] (T : Normalized N.powerBase.K G ((original C c main a).spaceAt i))

set_option maxHeartbeats 550000 in
theorem kept_move (hi : (refined C c main).rows i = none)
    (g : SlotOrbit.Fix (original C c main a).perm i) (t : G)
    (ht : ∃ u : N.powerBase.Kˣ, ∀ w, (original C c main a).projectAt i ((original C c main a).fixedAt i g w) =
      (u : N.powerBase.K) • T.act t ((original C c main a).projectAt i w)) :
    ∃ u : N.powerBase.Kˣ, ∀ v, (motion C c main a).move g.val v (.inl i) =
      (u : N.powerBase.K) • (T.reframe (identify C i c main a hi)).act t (v (.inl i)) := by
  let _ := C.fieldEquality
  refine (changes C c main).keep_factor (initial C) (SlotData.positive (positive C))
    a (.inl i) T g.val t hi ?_
  obtain ⟨u,hu⟩ := ht
  refine ⟨u,fun w => ?_⟩
  let l := fun j : C.activeSlots => w (.inl j)
  have he := C.movingSystem.atSlot_fourth i (SlotOrbit.up C.activePerm (original C c main a).group i g) l
  exact (congrArg ((original C c main a).projectAt i) he.symm).trans (hu (l i))

end Native
end

end GI.LogSquared.Coordinates

