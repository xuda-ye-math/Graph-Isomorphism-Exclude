module

public import GIE.Transport.Separation

@[expose] public section

/-! # The logarithmic stopping rule, with no restriction on the field -/

namespace GIE.Transport

open Finset

variable {I K : Type*} [DecidableEq I] [Field K]
  {A B : Family I} {d : ℕ}

theorem at_least_two (h : Agree K A B d) (hne : (A ∪ B).Nonempty) :
    2 ≤ A.card + B.card := by
  have he : (A.card : K) = (B.card : K) := by
    simpa only [entry_empty] using h ∅ (by simp)
  have hp := card_pos.mpr hne
  have hu := card_union_le A B
  by_contra! hn
  rcases (show A.card = 0 ∧ B.card = 1 ∨ A.card = 1 ∧ B.card = 0 by omega) with h | h <;>
    simp [h.1,h.2] at he

theorem varying (A B : Family I) (h : 1 < (A ∪ B).card) :
    ∃ i, (pos A i ∪ pos B i).Nonempty ∧ (neg A i ∪ neg B i).Nonempty := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
  have diff : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
    by_contra! e
    exact hxy (Finset.ext e)
  obtain ⟨i,hi⟩ := diff
  have perm (a : Finset I) (ha : a ∈ A ∪ B) (h : i ∈ a) :
      (pos A i ∪ pos B i).Nonempty := by
    rcases mem_union.mp ha with ha | ha
    · exact ⟨a, mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)⟩
    · exact ⟨a, mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)⟩
  have omitRow (a : Finset I) (ha : a ∈ A ∪ B) (h : i ∉ a) :
      (neg A i ∪ neg B i).Nonempty := by
    rcases mem_union.mp ha with ha | ha
    · exact ⟨a, mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)⟩
    · exact ⟨a, mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)⟩
  by_cases hix : i ∈ x
  · exact ⟨i,perm x hx hix,omitRow y hy (fun hiy => hi (iff_of_true hix hiy))⟩
  · exact ⟨i,perm y hy (by by_contra hiy; exact hi (iff_of_false hix hiy)),omitRow x hx hix⟩

theorem lower (h : Agree K A B d) (hd : Disjoint A B) (hne : (A ∪ B).Nonempty) :
    2^(d+1) ≤ A.card + B.card := by
  induction d generalizing A B with
  | zero => exact at_least_two h hne
  | succ d ih =>
    obtain ⟨i,u,v⟩ := varying A B (by rw [card_union_of_disjoint hd]; exact at_least_two h hne)
    obtain ⟨hp,hn⟩ := h.split i
    have a := ih hp (hd.mono (filter_subset _ _) (filter_subset _ _)) u
    have b := ih hn (hd.mono (filter_subset _ _) (filter_subset _ _)) v
    have c := split_card A i
    have e := split_card B i
    rw [pow_succ]
    omega

theorem support_bound (h : Agree K A B d) (hne : A ≠ B) :
    2^(d+1) ≤ A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have hu : ((A \ B) ∪ (B \ A)).Nonempty := by
    by_contra! e
    have := union_eq_empty.mp e
    exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp this.1)
      (sdiff_eq_empty_iff_subset.mp this.2))
  exact (lower h.cancel hd hu).trans
    (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset))

theorem detect_log (h : Agree K A B d) (hlog : Nat.log 2 (A.card + B.card) ≤ d) :
    A = B := by
  by_contra hn
  exact ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (A.card+B.card)).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hlog))).not_ge (support_bound h hn)

theorem detect [Fintype I] (h : Agree K A B d)
    (hd : min (Fintype.card I) (Nat.log 2 (A.card+B.card)) ≤ d) : A = B := by
  rcases min_le_iff.mp hd with hI | hlog
  · have h' : Agree K A B (Nat.log 2 (A.card+B.card)) :=
      fun s _ => h _ ((card_le_univ s).trans hI)
    exact detect_log h' le_rfl
  exact detect_log h hlog

end GIE.Transport
