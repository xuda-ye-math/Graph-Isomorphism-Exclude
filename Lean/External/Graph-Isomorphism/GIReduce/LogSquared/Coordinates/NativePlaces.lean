module

public import GIReduce.LogSquared.Coordinates.NativeLarge
public import GIReduce.LogSquared.Coordinates.NativeLinesAt

@[expose] public section

/-!
# Exhaustion by moving blocks, lines and retained large slots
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


def movable (x : C.activeSlots ⊕ C.otherSlots) := x ∈ Set.range (place C c main a)

instance movableTest : DecidablePred (movable C c main a) := Classical.decPred _

def number : Subtype (movable C c main a) ≃ positions C c main a :=
  (Equiv.ofInjective _ (place_injective C c main a)).symm

theorem number_place (x : Subtype (movable C c main a)) :
    place C c main a (number C c main a x) = x.val :=
  congrArg Subtype.val ((Equiv.ofInjective _ (place_injective C c main a)).apply_symm_apply x)

theorem lines_out (x : C.activeSlots ⊕ C.otherSlots) (h : lineIndex C c main x) :
    ¬movable C c main a x := by
  rintro ⟨j,rfl⟩
  exact h (unchanged C c main a j)

theorem outside (x : C.activeSlots ⊕ C.otherSlots) (hx : ¬movable C c main a x)
    (hl : ¬lineIndex C c main x) : ¬(original C c main a).split.moves (sumIndex C) x := by
  intro hs
  cases x with
  | inr i => exact hl trivial
  | inl i =>
    by_cases h : compress C i
    · exact hx ⟨.inl ⟨⟨i,hs⟩,h⟩,rfl⟩
    exact hx ⟨.inr ⟨i,h,of_not_not hl⟩,rfl⟩

theorem prior_out (x : C.activeSlots ⊕ C.otherSlots) (hl : ¬lineIndex C c main x) :
    ¬SlotSplit.line (sumIndex C) x := by
  cases x with
  | inl _ => exact id
  | inr _ => exact (hl trivial).elim

end Native
end

end GI.LogSquared.Coordinates

