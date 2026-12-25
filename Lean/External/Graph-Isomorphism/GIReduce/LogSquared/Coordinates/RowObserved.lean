module

public import GIReduce.LogSquared.Coordinates.RowBranch
public import GIReduce.LogSquared.Coordinates.LetterImage

@[expose] public section

/-!
# Actions on the four retained atomic quotients
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

open GI.Vector.Source.Atoms
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable (i : C.activeSlots)

abbrev spaceAt := ((simpleSlots C).pieces i).four.W (R.label i)
abbrev projectAt := ((simpleSlots C).pieces i).four.q (R.label i)

abbrev fixedAt (g : SlotOrbit.Fix R.perm i) :=
  fourth N.powerBase.K ((C.fixedAction i).act (SlotOrbit.up C.activePerm R.group i g))

variable (hi : compress C i)

def observed : Normalized N.powerBase.K (formal (R.sets i hi) (ambient i hi)) (R.spaceAt i) :=
  ((simpleSlots C).optional i).atomicAction hi (R.label i)
    (letterExtension C i hi)
    (numberedSection _ _ (letterExtension C i hi).full)
    (numberedSection_right _ _ _)

theorem observed_word (g : C.slotFix i) (k : stabilizer (R.sets i hi) (ambient i hi))
    (h : letterPerm C i hi g = k.val) :
    ∃ c : N.powerBase.Kˣ, ∀ v, R.projectAt i (fourth N.powerBase.K ((C.fixedAction i).act g) v) =
      (c : N.powerBase.K) • (R.observed i hi).act (toFormal _ _ k) (R.projectAt i v) := by
  apply ((simpleSlots C).optional i).atomic_factor hi (R.label i)
    (letterExtension C i hi)
    (numberedSection _ _ (letterExtension C i hi).full)
    (numberedSection_right _ _ _) k ((C.fixedAction i).act g)
  have he : (letterPerm C i hi).rangeRestrict g =
      (⟨k.val,k.property.1⟩ : ambient i hi) := Subtype.ext h
  have ht := SlotFrame.measured_factor C i (letterPerm C i hi) (letterKernel C i hi) g
  rw [he] at ht
  exact ht

theorem observed_factor (g : SlotOrbit.Fix R.perm i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, R.projectAt i (R.fixedAt i g v) =
      (c : N.powerBase.K) • (R.observed i hi).act (R.read i hi g) (R.projectAt i v) :=
  R.observed_word i hi (SlotOrbit.up C.activePerm R.group i g) (R.stationary i hi g) rfl

abbrev bigAction (j : R.Big) := R.observed j.val (R.compressed j)

def intact (hn : ¬ compress C i) :
    Normalized N.powerBase.K (C.movingAut i).range (R.spaceAt i) :=
  ((simpleSlots C).optional i).plainAction (R.label i) hn (SlotFrame.measuredFourth C i)

theorem intact_word (hn : ¬ compress C i) (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, R.projectAt i (fourth N.powerBase.K ((C.fixedAction i).act g) v) =
      (c : N.powerBase.K) • (R.intact i hn).act ((C.movingAut i).rangeRestrict g) (R.projectAt i v) :=
  ((simpleSlots C).optional i).plain_factor (R.label i) hn (SlotFrame.measuredFourth C i)
    ((C.movingAut i).rangeRestrict g) ((C.fixedAction i).act g) (SlotFrame.measuredFourth_factor C i g)

end Row

end Native
end

end GI.LogSquared.Coordinates
