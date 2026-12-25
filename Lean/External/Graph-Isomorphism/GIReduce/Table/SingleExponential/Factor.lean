module

public import GITheory.Table.SingleExponential.Exposure
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Recognition
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Rows

@[expose] public section

/-!
# The ordered kernel of a moving factor

Each active key already records an explicit simple permutation
projection. Its compressed kernel generators suffice to find the
letter action. The chart and all of its induced row numbers agree
with those of the original presentation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Tables.Fixed.Recognition GI.Simple

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

theorem plain_size (main : GI.CFSG.Factors) (hi : ¬C.needsLetters i) :
    Nat.card (MulAut (C.movingType i)) ≤ 2 ^ (letterCut d + 1) := by
  by_cases ha : NaturalAlternating (C.movingType i)
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (inner (C.movingType i))
    change _ = Nat.card (Outer (C.movingType i)) * _ at h
    rw [h,ha.outer_card,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.card_le_card_of_surjective _
      MulAut.conj.rangeRestrict_surjective).trans (le_of_not_gt hi))
  exact (C.moving_order i main ha).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

variable [DecidableEq P]

def factorLow : List (C.upperSection i) :=
  C.activeRoots i.1.val ((C.activeIndex i.1.val).symm i.2)

theorem factorLow_eq : listGroup (C.factorLow i) = (C.upperRead i).ker := by
  refine (C.activeRoots_eq i.1.val ((C.activeIndex i.1.val).symm i.2)).trans ?_
  ext g
  refine (C.active_test i.1.val ((C.activeIndex i.1.val).symm i.2) g).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

theorem factorLow_length : (C.factorLow i).length ≤ Fintype.card P ^ 2 :=
  ((C.activeMaps i.1.val).item ((C.activeIndex i.1.val).symm i.2)).kernel_length _ _

variable (main : GI.CFSG.Factors) (hi : C.needsLetters i)

def factorPresentation :=
  (C.letterPresentation i main hi).rebase (C.factorLow i) (C.factorLow_eq i) (C.factorLow_length i)

def factorHit : (C.factorPresentation i main hi).Hit :=
  (C.letterPresentation i main hi).rebaseHit (C.factorLow i) (C.factorLow_eq i) (C.factorLow_length i)

theorem factorHit_eq :
    C.factorHit i main hi = (C.factorPresentation i main hi).search.hit :=
  (C.letterPresentation i main hi).rebaseHit_eq (C.factorLow i) (C.factorLow_eq i)
    (C.factorLow_length i)

theorem factorSample_eq :
    (C.factorPresentation i main hi).sample (C.factorHit i main hi) = C.letterSample i main hi := rfl

end GI.Vector.Affine.Frame.Chief
