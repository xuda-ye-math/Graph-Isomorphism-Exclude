module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Record
public import GIReduce.Bound.Height.Second.Mass

@[expose] public section

/-!
# Local record widths of the two upper constructions

An ordinary quotient keeps all slot fibers. On a paired
quotient each slot belongs to one copy of an original slot.
Dropping the copy index is injective on each such fiber.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Tasks GI.Bound GI.Faithful.Layer

variable {d : ℕ} {j : Internal d} (F : Frame j)

def oldPoint (j : Internal d) (y : Fin (j.degree+j.degree)) :=
  Sum.elim id id (finSumFinEquiv.symm y)

theorem old_owner (y : Fin (j.degree+j.degree)) :
    F.owner (oldPoint j y) = F.undouble (F.numbering.symm (F.pairedOwner y)) := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := j.degree) (n := j.degree)).surjective y
  rw [oldPoint,Equiv.symm_apply_apply,F.paired_owner,Equiv.symm_apply_apply]
  cases u <;> rfl

theorem old_injective (y z : Fin (j.degree+j.degree))
    (he : F.pairedOwner y = F.pairedOwner z) (hp : oldPoint j y = oldPoint j z) : y = z := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := j.degree) (n := j.degree)).surjective y
  obtain ⟨v,rfl⟩ := (finSumFinEquiv (m := j.degree) (n := j.degree)).surjective z
  rw [F.paired_owner,F.paired_owner,F.numbering.injective.eq_iff] at he
  rw [oldPoint,oldPoint,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hp
  apply congrArg finSumFinEquiv
  cases u <;> cases v
  · exact congrArg Sum.inl hp
  · cases he
  · cases he
  exact congrArg Sum.inr hp

variable (B : Slice j.base) (h : F.Bundled B) (z : GeneratorCoset F.Fiber)

theorem paired_slot_size (i : Fin F.pairedCount) :
    (F.pairedFrame B h z).slotSize i ≤ F.slotSize (F.undouble (F.numbering.symm i)) := by
  apply ((F.pairedFrame B h z).slotSize_card i).le.trans
  rw [F.slotSize_card]
  let p := fun y : {y // F.pairedOwner y = i} =>
    (⟨oldPoint j y.val,(F.old_owner y.val).trans (congrArg (fun t => F.undouble (F.numbering.symm t))
      y.property)⟩ : {y // F.owner y = F.undouble (F.numbering.symm i)})
  change Fintype.card {y // F.pairedOwner y = i} ≤ _
  exact Fintype.card_le_of_injective p fun y w he =>
    Subtype.ext (F.old_injective _ _ (y.property.trans w.property.symm) (congrArg Subtype.val he))

theorem paired_width : (F.pairedFrame B h z).localRecord.width ≤ F.localRecord.width := by
  change (F.pairedFrame B h z).slotWidth ≤ F.slotWidth
  apply Finset.sup_le
  intro i _
  exact (F.paired_slot_size B h z i).trans (F.slot_le _)

theorem upper_width : (F.upperFrame B h).localRecord.width = F.localRecord.width := rfl

theorem upper_move (W : ℕ) :
    Record.Move W F.localRecord (F.upperFrame B h).localRecord :=
  .transfer (F.upper_width B h).le (Nat.cast_le.mpr (F.upper_taskMass B h))

theorem paired_move (W : ℕ) :
    Record.Move W F.localRecord (F.pairedFrame B h z).localRecord := by
  apply Record.Move.quotient (by intro he; cases he) (F.paired_width B h z)
  change ((F.pairedFrame B h z).taskMass : ℝ) ≤ 2^18 * F.taskMass
  exact_mod_cast (F.double_taskMass z B h).trans
    (Nat.mul_le_mul_right F.taskMass (show 2 ≤ 2^18 by decide))

end GI.Faithful.Ordinary.Frame
