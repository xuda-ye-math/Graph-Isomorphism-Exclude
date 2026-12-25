module

public import GIReduce.LogSquared.Coordinates.OptionalValue
public import GIReduce.LogSquared.Coordinates.RowObserved

@[expose] public section

/-! # Exact observation from any realization of the recovered letter permutation -/

set_option autoImplicit false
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

variable (hi : compress C i)

abbrev recoverLetters (x : formal (R.sets i hi) (ambient i hi)) :=
  numberedSection (R.sets i hi) (ambient i hi) (letterPerm_full C i hi) x

theorem observed_at (x : formal (R.sets i hi) (ambient i hi)) (hx : x ≠ 1)
    (g : C.slotFix i) (hg : letterPerm C i hi g = (R.recoverLetters i hi x).val)
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace i)) :
    (R.observed i hi).act x (R.projectAt i v) =
      R.projectAt i (fourth N.powerBase.K (SlotFrame.action C i g) v) := by
  have h := ExactAction.port ((simpleSlots C).optional i) hi (R.label i)
    (letterExtension C i hi) (numberedSection _ _ (letterExtension C i hi).full)
    (numberedSection_right _ _ _) x hx v
  let k := R.recoverLetters i hi x
  have he : (⟨k.val,k.property.1⟩ : ambient i hi) =
      (letterPerm C i hi).rangeRestrict g := Subtype.ext hg.symm
  have ht := (congrArg (SlotFrame.measuredImage C i (letterPerm C i hi)
    (letterKernel C i hi)).act he).trans
    (SlotFrame.image_at C i (letterPerm C i hi) (letterKernel C i hi) g)
  exact h.trans (congrArg (fun A => R.projectAt i (fourth N.powerBase.K A v)) ht)

end Row
end Native
end
end GI.LogSquared.Coordinates
