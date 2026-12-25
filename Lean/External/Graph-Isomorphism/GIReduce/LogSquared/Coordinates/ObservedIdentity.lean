module

public import GIReduce.LogSquared.Coordinates.LetterRecovery

@[expose] public section

/-! # A test for the exceptional identity case using only the recovered permutation -/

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

theorem recovered_one (x : formal (R.sets i hi) (ambient i hi)) :
    (R.recoverLetters i hi x).val = 1 ↔ x = 1 := by
  constructor
  · intro h
    have k : R.recoverLetters i hi x = 1 := Subtype.ext h
    have e : toFormal _ _ (R.recoverLetters i hi x) = x :=
      numberedSection_right _ _ (letterPerm_full C i hi) x
    rw [k,map_one] at e
    exact e.symm
  · rintro rfl
    let B := R.sets i hi
    have h1 : plain B (1 : Ambient B) = 1 := map_one (ExactAction.extendAtoms B)
    change Atoms.recover B (List.finRange _) (1 : Ambient B) = _
    rw [Atoms.recover,h1,map_one]
    exact ite_eq_left rfl

theorem observed_lift (x : formal (R.sets i hi) (ambient i hi)) :
    ∃ g : C.slotFix i, letterPerm C i hi g = (R.recoverLetters i hi x).val :=
  (R.recoverLetters i hi x).property.1

theorem observed_apply (x : formal (R.sets i hi) (ambient i hi))
    (g : C.slotFix i) (hg : letterPerm C i hi g = (R.recoverLetters i hi x).val)
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace i)) :
    (R.observed i hi).act x (R.projectAt i v) =
      R.projectAt i (if (R.recoverLetters i hi x).val = 1 then v
        else fourth N.powerBase.K (SlotFrame.action C i g) v) := by
  split
  · rename_i h
    rw [(R.recovered_one i hi x).mp h]
    exact (R.observed i hi).one _
  · rename_i h
    exact R.observed_at i hi x (mt (R.recovered_one i hi x).mpr h) g hg v

end Row
end Native
end
end GI.LogSquared.Coordinates
