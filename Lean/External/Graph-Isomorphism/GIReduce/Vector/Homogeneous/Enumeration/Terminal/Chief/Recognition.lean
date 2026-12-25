module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Stationary
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Atoms
public import GIReduce.Vector.Affine.Principal.Regular
public import GITheory.Group.Classification.Size
public import GITheory.Bound.Enumeration.LocalFactor

@[expose] public section

/-!
# Recognizing the large alternating slots on the original cover

The order test uses the regular orbit of a single projected factor.
This orbit has at most d! points. Only the larger factors have to be
recognized. Every other slot has a bounded automorphism group, even
when it belongs to the alternating family.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra.Transport GI.Simple
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.Tables.Fixed.Recognition

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

def letterCut (d : ℕ) := 17408 * (Scales.mk d).vectorPad.r ^ 2

def needsLetters : Prop := 2 ^ letterCut d < Nat.card (C.movingType i)

instance needsLetters_dec : Decidable (C.needsLetters i) := by
  unfold needsLetters
  infer_instance

theorem needsLetters_stable (g : N.G) :
    C.needsLetters (C.activePerm g i) ↔ C.needsLetters i := by
  rw [needsLetters,needsLetters,Nat.card_congr (C.movingAt g i _ rfl).toEquiv]

theorem moving_embeds : EmbedsSym d (C.movingType i) :=
  N.bounded.2 _ (C.relative_slot_section i)

theorem upperRead_bound :
    Nat.card (C.upperRead i).range ≤ GI.Enumeration.workScale d :=
  (C.upperRead i).range.card_le_card_group.trans
    ((C.moving_embeds i).card.trans (GI.Enumeration.Local.factorial_le_work d))

theorem moving_card : Nat.card (C.movingType i) = Nat.card (C.upperRead i).range :=
  Nat.card_congr (Equiv.ofBijective (C.upperRead i).range.subtype
    ⟨Subtype.val_injective,fun t => ⟨⟨t,C.upperRead_onto i t⟩,rfl⟩⟩).symm

theorem moving_order (main : GI.CFSG.Factors) (ha : ¬ NaturalAlternating (C.movingType i)) :
    Nat.card (MulAut (C.movingType i)) ≤ 2 ^ letterCut d :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (main.vector_aut_clog_all (s := Scales.mk d)
      (C.moving_embeds i) ha))

theorem letterDegree (main : GI.CFSG.Factors) (hi : C.needsLetters i) :
    ∃ v, 9 ≤ v ∧ v ≤ d ∧ Nonempty (C.movingType i ≃* alternatingGroup (Fin v)) := by
  have ha : NaturalAlternating (C.movingType i) := by
    by_contra h
    exact hi.not_ge ((Nat.card_le_card_of_injective _ GI.Simple.conj_injective).trans
      (C.moving_order i main h))
  obtain ⟨v,hv,⟨e⟩⟩ := ha
  refine ⟨v,?_,Simple.alt_degree_le (by omega) e (C.moving_embeds i),⟨e⟩⟩
  by_contra! ht
  apply hi.not_ge
  rw [Nat.card_congr e.toEquiv]
  apply le_trans (alternatingGroup (Fin v)).card_le_card_group
  rw [Nat.card_perm,Nat.card_fin]
  have hb : 16 ≤ letterCut d := (by decide : 16 ≤ 17408).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Scales.mk d).vectorPad.r_pos))
  exact (Nat.factorial_le (show v ≤ 8 by omega)).trans
    ((by decide : Nat.factorial 8 ≤ 2^16).trans (Nat.pow_le_pow_right (by decide) hb))

theorem plain_bound (main : GI.CFSG.Factors) (hi : ¬C.needsLetters i) :
    Nat.card (MulAut (C.movingType i)) ≤ 2 ^ (100000 * (adaptive d N.dimension).r ^ 2) := by
  have hcut : letterCut d + 1 ≤ vectorLimit d := by
    have hp := Nat.pow_pos (n := 2) (Scales.mk d).vectorPad.r_pos
    unfold letterCut vectorLimit
    omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (hcut.trans (adaptive_limit _ _)))
  by_cases ha : NaturalAlternating (C.movingType i)
  · have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (inner (C.movingType i))
    change _ = Nat.card (Outer (C.movingType i)) * _ at h
    rw [h,ha.outer_card,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.card_le_card_of_surjective _
      MulAut.conj.rangeRestrict_surjective).trans (le_of_not_gt hi))
  exact (C.moving_order i main ha).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

abbrev upperSection := C.activeSeries.upper i.1.val

def upperGenerators : List (C.upperSection i) :=
  asMembers _ (C.upper i.1.val.val).gens (C.upper i.1.val.val).generated

theorem upperGenerators_top : listGroup (C.upperGenerators i) = ⊤ :=
  asMembers_generated _ _ _

theorem upperGenerators_length :
    (C.upperGenerators i).length ≤ Fintype.card P ^ 2 := by
  unfold upperGenerators asMembers
  erw [List.length_map,List.length_attach]
  exact (C.upper i.1.val.val).short

abbrev factorEq : DecidableEq (C.movingType i) := Classical.typeDecidableEq _

variable [DecidableEq P]

def upperLow : List (C.upperSection i) :=
  letI := C.factorEq i
  SmallImage.kernel (C.upperRead i) (C.upperGenerators i) (C.upperGenerators_top i)
    _ (C.upperRead_bound i) (N.numberedDomain.restrict _)

theorem upperLow_eq : listGroup (C.upperLow i) = (C.upperRead i).ker :=
  letI := C.factorEq i
  SmallImage.kernel_eq _ _ _ _ _ _

theorem upperLow_length : (C.upperLow i).length ≤ Fintype.card P ^ 2 := by
  let := C.factorEq i
  exact (SmallImage.kernel_short (C.upperRead i) (C.upperGenerators i) (C.upperGenerators_top i)
    _ (C.upperRead_bound i) (N.numberedDomain.restrict _)).trans_eq
      (congrArg (fun m => m ^ 2) (Fintype.card_fin _))

variable (main : GI.CFSG.Factors) (hi : C.needsLetters i)

def letterPresentation :
    Presentation (Fintype.card P) d (C.upperSection i) (C.movingType i) where
  domain := N.numberedDomain.restrict _
  project := C.upperRead i
  onto := C.upperRead_onto i
  gens := C.upperGenerators i
  generated := C.upperGenerators_top i
  short := C.upperGenerators_length i
  low := C.upperLow i
  kernel := C.upperLow_eq i
  short_low := C.upperLow_length i
  order := Nat.card (C.upperRead i).range
  exact_order := (C.moving_card i).symm
  model := C.letterDegree i main hi

def letterSample :=
  let y := C.letterPresentation i main hi
  y.sample y.search.hit

def letterCount :=
  letI := C.factorEq i
  (C.letterSample i main hi).points.length

def letterModel : C.movingType i ≃* alternatingGroup (Fin (C.letterCount i main hi)) :=
  letI := C.factorEq i
  (C.letterSample i main hi).recognize

theorem letterSize : 9 ≤ C.letterCount i main hi ∧ C.letterCount i main hi ≤ d :=
  letI := C.factorEq i
  (C.letterSample i main hi).size

theorem letterSeven : 7 ≤ Nat.card (Fin (C.letterCount i main hi)) := by
  rw [Nat.card_fin]
  exact (by decide : 7 ≤ 9).trans (C.letterSize i main hi).1

end GI.Vector.Affine.Frame.Chief

end
