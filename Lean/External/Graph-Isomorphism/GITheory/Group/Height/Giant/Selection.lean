module

public import GITheory.Group.Height.Giant.Lift

@[expose] public section

/-!
# When the general bound is insufficient

The peak factor must have more than fifteen sixteenths of the
available binary length. It occurs with multiplicity one, and the
square estimate for alternating prices rules out that family.
-/

namespace GI.Height.Giant

open Subgroup ChiefStep

universe u

variable {G : Type u} [Group G] [Finite G] {A B V : Subgroup G} {t : ℕ}

structure Chosen (t : ℕ) (A B : Subgroup G) [A.Normal] [B.Normal] : Prop extends Lift A B where
  simple : IsSimpleGroup (sectionGroup A B)
  perfect : Group.IsPerfect (sectionGroup A B)
  ordinary : ¬ 5 ≤ letters (sectionGroup A B)
  high : 15*t < 16*volume (sectionGroup A B)

theorem alternative (V : Subgroup G) [V.Normal]
    (ht : cutoff ≤ t) (hv : volume V ≤ t) :
    peak V + slack (2*t) + 1 ≤ multiplier * cap t ∨
      ∃ (A B : Subgroup G) (_ : A.Normal) (_ : B.Normal), Chosen t A B ∧ B ≤ V := by
  by_cases hc : peak V + slack (2*t) + 1 ≤ multiplier * cap t
  · exact Or.inl hc
  right
  have hn : 2*t ≤ 2*t := le_rfl
  have hp : 0 < peak V := by
    have hh := slack.proper (x := 0) ht hn (by omega)
    omega
  obtain ⟨A,B,_,_,h,hb,he⟩ := Lift.locate V hp
  have := section_normal (B := A) (U := B)
  have hx : ¬ IsMulCommutative (sectionGroup A B) := by
    intro _
    rw [peak.solvable (sectionGroup A B)] at he
    exact hp.ne he
  obtain ⟨T,_,_,_,_,I,_,_,⟨e⟩⟩ := h.chief.section_minimal.power hx
  have hp' : peak V = price T := he.symm.trans ((peak.power e).trans (peak.simple T))
  have hh : Nat.card I * volume T ≤ t := by
    rw [← volume.power e]
    exact (Nat.le_add_left _ _).trans
      ((volume.interval h.strict.le).ge.trans ((volume.injective _ (inclusion_injective hb)).trans hv))
  have hx' := (Nat.le_mul_of_pos_left _ (Nat.card_pos (α := I))).trans hh
  have hbig : 15*t < 16*volume T := by
    by_contra! hsmall
    have ha := slack.proper ht hn hsmall
    have hu := hp'.le.trans (price_le_cap T)
    omega
  have hother : ¬ 5 ≤ letters T := by
    intro hT
    obtain ⟨_,⟨f⟩⟩ := letters_mem hT
    rw [hp',price_alt hT f] at hc
    rw [Alternating.volume_eq hT f] at hx'
    exact hc (slack.alternating ht hn hx' (Alternating.square hT))
  have hi : Nat.card I ≤ 1 := by
    by_contra! hn
    have hu := (Nat.mul_le_mul_right (volume T) (show 2 ≤ Nat.card I from hn)).trans hh
    omega
  have : Subsingleton I := Finite.card_le_one_iff_subsingleton.mp hi
  obtain ⟨i⟩ := ‹Nonempty I›
  let : Unique I := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  let f := e.trans (MulEquiv.piUnique fun _ => T)
  have hf : Group.IsPerfect (sectionGroup A B) :=
    Group.IsPerfect.ofSurjective (f := f.symm.toMonoidHom) f.symm.surjective
  refine ⟨A,B,_,_,⟨h,f.isSimpleGroup,hf,?_,?_⟩,hb⟩
  · rwa [letters_congr f]
  rwa [volume.congr f]

theorem Chosen.quotient [A.Normal] [B.Normal] (h : Chosen t A B)
    {E : Subgroup G} [E.Normal] (he : E ≤ A) :
    let _ := section_normal (B := E) (U := A)
    let _ := section_normal (B := E) (U := B)
    Chosen t (sectionGroup E A) (sectionGroup E B) := by
  have := section_normal (B := E) (U := A)
  have := section_normal (B := E) (U := B)
  let e := Lift.quotientEquiv (B := B) he
  have := h.simple
  have := h.perfect
  refine ⟨h.toLift.quotient he,e.isSimpleGroup,
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective,?_,?_⟩
  · rw [letters_congr e]
    exact h.ordinary
  rw [volume.congr e]
  exact h.high

end GI.Height.Giant

