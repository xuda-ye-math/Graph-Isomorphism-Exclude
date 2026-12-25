module

public import GITheory.Group.Height.Solvable.Outer
public import GITheory.Group.Height.Endpoints
public import GITheory.Group.Simple.Alternating.Outer

@[expose] public section

/-!
# A local height bound on the outer action

All subgroup estimates are explicit here. This avoids invoking
monotonicity on sections, which uses the outer estimates itself.
Small groups use only an elementary bound on automorphism counts.
-/

namespace GI.Height.OuterBudget

open GI.Simple

variable {T : Type} [Group T] [Finite T] {e t : ℕ}

/-- Every possible image of the outer action has the same height bound. -/
def Fits (T : Type) [Group T] [Finite T] (e : ℕ) : Prop :=
  ∀ U : Subgroup (Outer T), At e U

/-- One local estimate suffices both for small and for growing volumes. -/
def Low (T : Type) [Group T] [Finite T] : Prop :=
  ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧ Fits T e

theorem Fits.of_derived (h : Subgroup.derivedSeries (Outer T) e = ⊥) : Fits T e :=
  At.derived_subgroup h

theorem Fits.of_log (h : multiplier * Nat.log 2 (Nat.card (Outer T)) ≤ e) : Fits T e := by
  intro U
  exact (At.scaled_mass U).mono ((Nat.mul_le_mul_left _ ((mass.le_log U).trans
    (Nat.log_mono_right U.card_le_card_group))).trans h)

theorem Low.at_volume (h : Low T) (ht : 2^64 ≤ t) (hv : volume T ≤ t) :
    ∃ e : ℕ, e^2 ≤ 256*t ∧ Fits T e := by
  obtain ⟨e,hb,hf⟩ := h
  exact ⟨e,hb.trans (Nat.mul_le_mul_left _ (max_le ht hv)),hf⟩

theorem Low.of_solvable (h : Group.IsSolvable (Outer T)) : Low T := by
  obtain ⟨e,hd,he⟩ := outer_steps T (le_max_left _ _) (le_max_right _ _)
  exact ⟨e,he,Fits.of_derived hd⟩

theorem Low.of_order
    (h : (multiplier * Nat.log 2 (Nat.card (Outer T)))^2 ≤ 256 * max (2^64) (volume T)) :
    Low T :=
  ⟨_,h,Fits.of_log le_rfl⟩

theorem Fits.of_small (h : Nat.card T ≤ 2^1024) : Fits T (2^36) := by
  have hu : Nat.card (Outer T) ≤ 2^(1024^2) :=
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (inner T))).trans
      (aut_square h)
  have hh := Nat.log_mono_right (b := 2) hu
  rw [Nat.log_pow (by decide : 1 < 2)] at hh
  exact Fits.of_log ((Nat.mul_le_mul_left multiplier hh).trans (by decide))

theorem Low.of_small (h : Nat.card T ≤ 2^1024) : Low T :=
  ⟨2^36,(show (2^36)^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_small h⟩

theorem Fits.of_natural (h : NaturalAlternating T) : Fits T 1 := by
  obtain ⟨v,hv,⟨f⟩⟩ := h
  exact Fits.of_derived (alternating_outer_derived (by rw [Nat.card_fin]; exact hv) f)

theorem Low.of_natural (h : NaturalAlternating T) : Low T :=
  ⟨1,(show 1^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_natural h⟩

set_option exponentiation.threshold 1024 in
theorem alternating_steps {v : ℕ} (hv : 5 ≤ v) (f : T ≃* alternatingGroup (Fin v)) :
    ∃ e : ℕ, Fits T e ∧ e ≤ 2^36 := by
  by_cases h : 7 ≤ v
  · exact ⟨1,Fits.of_natural ⟨v,h,⟨f⟩⟩,by decide⟩
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨_,Fits.of_small ?_,le_rfl⟩
  rw [Nat.card_congr f.toEquiv,nat_card_alternatingGroup,Nat.card_fin]
  have hh : Nat.factorial 6 / 2 ≤ 2^10 := by decide
  have hl : (2:ℕ)^10 ≤ 2^1024 :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 10 ≤ (1024:ℕ))
  exact (Nat.div_le_div_right (Nat.factorial_le (show v ≤ 6 by omega))).trans (hh.trans hl)

theorem Low.of_alternating (h : 5 ≤ letters T) : Low T := by
  obtain ⟨_,⟨f⟩⟩ := letters_mem h
  obtain ⟨e,he,hb⟩ := alternating_steps h f
  refine ⟨e,(Nat.pow_le_pow_left hb _).trans ?_,he⟩
  exact (show (2^36)^2 ≤ 256*2^64 by decide).trans (Nat.mul_le_mul_left _ (le_max_left _ _))

end GI.Height.OuterBudget
