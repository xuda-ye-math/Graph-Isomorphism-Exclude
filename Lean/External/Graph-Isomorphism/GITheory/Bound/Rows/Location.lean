module

public import GITheory.Group.Simple.Power

@[expose] public section

/-!
# Unique location inside a product modulo correlations

A quotient can identify central subgroups of distinct direct
factors. Their images still commute. A perfect simple subgroup,
normal in a normal layer of that quotient, therefore lies in a
unique image if the layer lies in their join.
-/

namespace GI.Faithful.Rows

open Subgroup

variable {G : Type*} [Group G] {E S R : Subgroup G} [E.Normal]
    [IsSimpleGroup S] [Group.IsPerfect S]

omit [IsSimpleGroup S] in
theorem centralizes_of_disjoint (hs : S ≤ E) (he : E ≤ normalizer S)
    (hr : S ≤ normalizer R) (hd : Disjoint R S) : ⁅S,R⁆ = ⊥ := by
  have h₁ : ⁅S,R⁆ ≤ E := (commutator_mono hs le_rfl).trans (commutator_le_left E R)
  have h₂ : ⁅S,R⁆ ≤ R := le_normalizer_iff_commutator_le_right.mp hr
  have h₃ : ⁅⁅S,R⁆,S⁆ = ⊥ := by
    apply le_bot_iff.mp
    exact (le_inf ((commutator_mono h₂ le_rfl).trans
      (le_normalizer_iff_commutator_le_left.mp hr))
      (le_normalizer_iff_commutator_le_right.mp (h₁.trans he))).trans hd.le_bot
  have h₄ := commutator_commutator_eq_bot_of_rotate h₃
    (show ⁅⁅R,S⁆,S⁆ = ⊥ by rw [commutator_comm R S]; exact h₃)
  rwa [isPerfect_iff.mp (inferInstance : Group.IsPerfect S)] at h₄

theorem location_iff (hs : S ≤ E) (he : E ≤ normalizer S)
    (hr : S ≤ normalizer R) : S ≤ R ↔ ⁅S,R⁆ ≠ ⊥ := by
  constructor
  · intro h hz
    have hl : S ≤ ⊥ := by
      conv_lhs => rw [← isPerfect_iff.mp (inferInstance : Group.IsPerfect S)]
      exact (commutator_mono le_rfl h).trans hz.le
    obtain ⟨s,hne⟩ := exists_ne (1 : S)
    exact hne (Subtype.ext (Subgroup.mem_bot.mp (hl s.property)))
  · intro hn
    have := normal_subgroupOf_of_le_normalizer hr
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (R.subgroupOf S) with h | h
    · exact False.elim (hn (centralizes_of_disjoint hs he hr (subgroupOf_eq_bot.mp h)))
    exact subgroupOf_eq_top.mp h

variable {ι : Type*} (A : ι → Subgroup G)
    (hc : ∀ i j : ι, i ≠ j → ⁅A i,A j⁆ = ⊥)

include hc in
theorem join_normalizes (i : ι) : (⨆ j, A j) ≤ normalizer (A i) := by
  apply iSup_le
  intro j
  by_cases h : j = i
  · exact h.symm ▸ le_normalizer
  rw [le_normalizer_iff_commutator_le_right,hc j i h]
  exact bot_le

include hc in
theorem unique_location (hs : S ≤ E) (he : E ≤ normalizer S)
    (h : S ≤ ⨆ i, A i) : ∃! i, S ≤ A i := by
  have hi (i : ι) := location_iff hs he (h.trans (join_normalizes A hc i))
  have ht : ⁅S,S⁆ ≠ ⊥ := (location_iff hs he le_normalizer).mp le_rfl
  have hex : ∃ i, S ≤ A i := by
    by_contra hn
    apply ht
    rw [commutator_eq_bot_iff_le_centralizer]
    apply h.trans
    apply iSup_le
    intro i
    rw [← commutator_eq_bot_iff_le_centralizer,commutator_comm]
    exact not_not.mp (fun he => hn ⟨i,(hi i).mpr he⟩)
  obtain ⟨i,hi'⟩ := hex
  refine ⟨i,hi',fun j hj => by_contra fun hne => ht ?_⟩
  exact le_bot_iff.mp ((commutator_mono hj hi').trans (hc j i hne).le)

end GI.Faithful.Rows
