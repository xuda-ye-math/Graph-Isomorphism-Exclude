module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Recognition
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalPerm
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.SimpleSlots
public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Extension

@[expose] public section

/-!
# Natural letter changes on recognized chief factors

A separate three-cycle search on each large factor fixes its numbering.
The unique natural isomorphism between these numberings gives the action
on the retained sets. At a stationary slot it is the inverse of the
usual permutation induced by the stabilizer.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Equiv GI.Vector.Coordinates GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) [DecidableEq P]

section

variable (i : C.activeSlots) (main : GI.CFSG.Factors) (hi : C.needsLetters i)

abbrev lettersOf := Fin (C.letterCount i main hi)

def letterPerm : C.slotFix i →* Perm (C.lettersOf i main hi) :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (C.letterSeven i main hi))).symm.toMonoidHom.comp
    ((MulAut.congr (C.letterModel i main hi)).toMonoidHom.comp (C.movingAut i))

theorem letterPerm_conj (g : C.slotFix i) :
    (MulAut.conjNormal (C.letterPerm i main hi g) : MulAut (alternatingGroup (C.lettersOf i main hi))) =
      MulAut.congr (C.letterModel i main hi) (C.movingAut i g) :=
  (MulEquiv.ofBijective _ (GI.Alternating.conjugation_bijective
    (C.letterSeven i main hi))).apply_symm_apply _

theorem letterPerm_inner (g : C.upperSection i) :
    C.letterPerm i main hi (C.upperFix i g) = (C.letterModel i main hi (C.upperRead i g)).val := by
  apply (GI.Alternating.conjugation_bijective (C.letterSeven i main hi)).injective
  rw [letterPerm_conj,movingAut_upper,MulAut.conjNormal_val]
  apply MulEquiv.ext
  intro x
  simp [MulAut.congr_apply,MulAut.conj_apply]

theorem letterPerm_full : alternatingGroup (C.lettersOf i main hi) ≤ (C.letterPerm i main hi).range := by
  intro x hx
  obtain ⟨g,hg⟩ := ((C.letterModel i main hi).surjective.comp (C.upperRead_onto i)) ⟨x,hx⟩
  exact ⟨_,(C.letterPerm_inner i main hi g).trans (congrArg Subtype.val hg)⟩

theorem letterPerm_eq_one (g : C.slotFix i) :
    C.letterPerm i main hi g = 1 ↔ C.movingAut i g = 1 := by
  rw [← (GI.Alternating.conjugation_bijective (C.letterSeven i main hi)).injective.eq_iff,
    letterPerm_conj,map_one,map_eq_one_iff _ (MulAut.congr _).injective]

omit [DecidableEq P] in
theorem movingAt_stabilizer (g : C.slotFix i) :
    C.movingAt g.val i i (C.slot_fixed i g) = C.movingAut i g := rfl

end

variable (main : GI.CFSG.Factors)

section

variable (g : N.G) (i j : C.activeSlots) (h : C.activePerm g i = j)
    (hi : C.needsLetters i) (hj : C.needsLetters j)

def letterQuotient :
    alternatingGroup (C.lettersOf j main hj) ≃* alternatingGroup (C.lettersOf i main hi) :=
  ((C.letterModel j main hj).symm.trans (C.movingAt g i j h).symm).trans (C.letterModel i main hi)

theorem letter_exists :
    ∃ e : C.lettersOf j main hj ≃ C.lettersOf i main hi, e.altCongrHom = C.letterQuotient main g i j h hi hj := by
  have hj₇ : 7 ≤ Nat.card (C.lettersOf j main hj) := C.letterSeven j main hj
  have hi₇ : 7 ≤ Nat.card (C.lettersOf i main hi) := C.letterSeven i main hi
  exact (GI.Alternating.natural hj₇ (GI.Alternating.same_degree (by omega) (by omega)
    (C.letterQuotient main g i j h hi hj)) _).exists

def letterMove : C.lettersOf j main hj ≃ C.lettersOf i main hi :=
  (C.letter_exists main g i j h hi hj).choose

theorem letterMove_equiv :
    (C.letterMove main g i j h hi hj).altCongrHom = C.letterQuotient main g i j h hi hj :=
  (C.letter_exists main g i j h hi hj).choose_spec

theorem letterMove_apply (t : alternatingGroup (C.lettersOf j main hj)) :
    (C.letterModel j main hj).symm t =
      C.movingAt g i j h
        ((C.letterModel i main hi).symm ((C.letterMove main g i j h hi hj).altCongrHom t)) := by
  rw [C.letterMove_equiv,letterQuotient,MulEquiv.trans_apply,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]

end

theorem letterMove_one (i : C.activeSlots) (hi : C.needsLetters i) (h : C.activePerm 1 i = i) :
    C.letterMove main 1 i i h hi hi = Equiv.refl _ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (C.letterSeven i main hi))
  rw [C.letterMove_equiv,letterQuotient,C.movingAt_one]
  apply MulEquiv.ext
  intro t
  change (C.letterModel i main hi) ((C.letterModel i main hi).symm t) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rfl

theorem letterMove_mul (g h : N.G) (i j k : C.activeSlots)
    (hj : C.activePerm h i = j) (hk : C.activePerm g j = k) (he : C.activePerm (g*h) i = k)
    (hi : C.needsLetters i) (h₁ : C.needsLetters j) (h₂ : C.needsLetters k) :
    C.letterMove main (g*h) i k he hi h₂ =
      (C.letterMove main g j k hk h₁ h₂).trans (C.letterMove main h i j hj hi h₁) := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (C.letterSeven i main hi))
  apply MulEquiv.ext
  intro t
  have ht : ((C.letterMove main g j k hk h₁ h₂).trans (C.letterMove main h i j hj hi h₁)).altCongrHom t =
      (C.letterMove main h i j hj hi h₁).altCongrHom ((C.letterMove main g j k hk h₁ h₂).altCongrHom t) :=
    Subtype.ext rfl
  apply (C.letterModel i main hi).symm.injective
  apply (C.movingAt (g*h) i k he).injective
  rw [ht,← C.letterMove_apply,C.movingAt_mul g h i j k hj hk he,
    MulEquiv.trans_apply,← C.letterMove_apply,← C.letterMove_apply]

theorem letterMove_stabilizer (i : C.activeSlots) (hi : C.needsLetters i)
    (g : C.slotFix i) :
    C.letterMove main g.val i i (C.slot_fixed i g) hi hi =
      (C.letterPerm i main hi g)⁻¹ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (C.letterSeven i main hi))
  rw [C.letterMove_equiv,letterQuotient,C.movingAt_stabilizer,
    ← GI.Alternating.conjugation_eq,map_inv,C.letterPerm_conj]
  rfl


variable [Nontrivial N.V]

def alternatingSlot (i : C.activeSlots) (hi : C.needsLetters i) :
    Alternating.Slot N.powerBase.K (C.movingSpace i) where
  Ω := C.lettersOf i main hi
  large := (by decide : 6 ≤ 7).trans (C.letterSeven i main hi)
  dim := inferInstance
  nontrivial := by
    have : NeZero (C.refinement.dim (.inl i)) := ⟨ne_zero_of_lt
      ((by decide : 0 < 2).trans_le (C.refinement_degree i).1)⟩
    exact inferInstanceAs (Nontrivial (Fin (C.refinement.dim (.inl i)) → N.powerBase.K))
  ρ := (C.movingAction i).comap (C.letterModel i main hi).symm.toMonoidHom
  simple U hU := by
    apply C.movingSimple i U
    intro t
    obtain ⟨g,rfl⟩ := (C.letterModel i main hi).symm.surjective t
    exact hU g

theorem letter_compat (g : N.G) (i : C.activeSlots) (hi : C.needsLetters i) :
    let hj := (C.needsLetters_stable i g).mpr hi
    Alternating.Intertwines
      (C.alternatingSlot main (C.activePerm g i) hj).ρ (C.alternatingSlot main i hi).ρ
      (C.letterMove main g i _ rfl hi hj) (C.movingSystem.lift g i) := by
  intro hj a
  have h := C.movingFactor g i
    ((C.letterModel i main hi).symm ((C.letterMove main g i _ rfl hi hj).altCongrHom a))
  erw [← C.letterMove_apply main g i _ rfl hi hj a] at h
  exact h

def simpleSlots : SimpleSlots C.movingSystem where
  positive i := by
    rw [finrank_pi,Fintype.card_fin]
    exact (by decide : 0 < 2).trans_le (C.refinement_degree i).1
  C := C.needsLetters
  stable g i := C.needsLetters_stable i g
  slot := C.alternatingSlot main
  e := C.letterMove main
  one := C.letterMove_one main
  mul := C.letterMove_mul main
  compat := C.letter_compat main

end GI.Vector.Affine.Frame.Chief

end
