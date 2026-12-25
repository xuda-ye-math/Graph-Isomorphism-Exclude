module

public import GITheory.FPT.Local

@[expose] public section

/-!
# Excluding a large nonalternating section of the outer group

Push a bound for one subgroup to its simple quotient. The exact height
of that quotient is larger than the local budget, even when the acting
group is small. No monotonicity theorem for subgroups is used.
-/

namespace GI.Height.OuterBudget

open GI.Simple

variable {T S : Type} [Group T] [Finite T] [Group S] [Finite S]
    {e t : ℕ}

theorem Fits.section (h : Fits T e) (hs : IsSection (Outer T) S) : At e S := by
  obtain ⟨U,p,hp⟩ := hs
  exact (h U).image p hp

theorem Low.section (h : Low T) (hs : IsSection (Outer T) S) :
    (height S)^2 ≤ 256 * max (2^64) (volume T) := by
  obtain ⟨e,he,hf⟩ := h
  exact (Nat.pow_le_pow_left (height.le_iff.mpr (hf.section hs)) _).trans he

variable [IsSimpleGroup S] [Group.IsPerfect S]

theorem Low.price_section (h : Low T) (hs : IsSection (Outer T) S) :
    (price S)^2 ≤ 256 * max (2^64) (volume T) := by
  rw [← height.simple S]
  exact h.section hs

theorem Low.no_section (h : Low T) (hs : 256 * max (2^64) (volume T) < (price S)^2) :
    ¬ IsSection (Outer T) S :=
  fun hu => hs.not_ge (h.price_section hu)

theorem Low.no_large_section (h : Low T) (ho : ¬ 5 ≤ letters S)
    (ht : cutoff ≤ t) (hv : volume T ≤ t) (hs : 15*t < 16*volume S) :
    ¬ IsSection (Outer T) S := by
  apply h.no_section
  rw [price_other ho,mul_pow]
  have hm : max (2^64) (volume T) ≤ t := max_le (by have := cutoff_ge.trans ht; omega) hv
  have hc := cap.lower_square (show 2^64 ≤ volume S by have := cutoff_ge.trans ht; omega)
  unfold multiplier
  omega

theorem Low.no_self_section (h : Low S) (ho : ¬ 5 ≤ letters S) (hi : ¬ TypeI S) :
    ¬ IsSection (Outer S) S := by
  have ht := le_of_not_gt (mt (typeI_other ho).mpr hi)
  exact h.no_large_section ho ht le_rfl (by have := volume.pos S; omega)

theorem LowAt.no_large_section (h : LowAt CFSG.Scale.floor T) (ho : ¬ 5 ≤ letters S)
    (ht : cutoff ≤ t) (hv : volume T ≤ t) (hs : 15*t < 16*volume S) :
    ¬ IsSection (Outer T) S := by
  intro hu
  have hw := floor_cutoff.trans ht
  obtain ⟨e,he,hf⟩ := h.at_volume (by omega : CFSG.Scale.floor ≤ t) hv
  have hb := height.le_iff.mpr (hf.section hu)
  rw [height.simple S, price_other ho] at hb
  have hp := (Nat.pow_le_pow_left hb 2).trans he
  rw [mul_pow] at hp
  have hc := cap.lower_square (show 2^64 ≤ volume S by have := cutoff_ge.trans ht; omega)
  unfold multiplier at hp
  omega

end GI.Height.OuterBudget
