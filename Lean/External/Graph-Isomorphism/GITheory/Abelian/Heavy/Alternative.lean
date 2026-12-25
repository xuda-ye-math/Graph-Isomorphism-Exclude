module

public import GITheory.Abelian.Heavy.Crossing
public import GITheory.Abelian.Heavy.Unique

@[expose] public section

/-!
# The characteristic perfect subgroup alternative

The estimates use the integral mass, with the same price for the center
and the quotient. Above three times the complementary budget a suitable
chief factor necessarily passes the strict test. Below this threshold
the test itself implies the same bound on the complementary mass.
-/

namespace GI.Abelian.Heavy

open GI.Height Subgroup

variable {K : Type} [Group K] [Finite K] {D B : ℕ}

theorem from_central_lift {Q : Type} [Group Q] [Finite Q] {f : K →* Q}
    {F : Subgroup K} [F.Normal] {Y : Subgroup Q} [Y.Normal]
    (hf : Function.Surjective f) (hm : MinimalNormal Y) (hna : ¬ IsMulCommutative Y)
    (onto : F.map f = Y) (hc : f.ker ≤ centralizer (F : Set K))
    (small : mass K ≤ D + mass Y) (big : 3 * D < mass K) :
    Accept ⁅F,F⁆ ∧ mass (K ⧸ ⁅F,F⁆) + mass (center (⁅F,F⁆ : Subgroup K)) ≤ D := by
  let E := ⁅F,F⁆
  have := perfect_minimum hm hna
  have image : E.map f = Y := by
    change ⁅F,F⁆.map f = Y
    rw [map_commutator,onto,commutator_eq_self]
  have perfect : Group.IsPerfect E := by
    rw [Subgroup.isPerfect_iff]
    refine le_antisymm (commutator_le_self E) (derived_le hc ?_)
    rw [map_commutator,image,onto,commutator_eq_self]
  have central : f.ker ≤ centralizer (E : Set K) :=
    hc.trans (centralizer_le (show E ≤ F from commutator_le_self F))
  obtain ⟨e⟩ := center_equiv hm hna image central
  have := mass.congr e
  have := Accept.split E
  change Accept E ∧ mass (K ⧸ E) + mass (center E) ≤ D
  exact ⟨⟨perfect,separation_of_minimal hf hm image central,by omega⟩,by omega⟩

namespace Bounds

variable (h : Bounds K D B)
include h

theorem above (hD : 0 < D) (big : 3 * (Nat.log 2 D + B) < mass K) :
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
      mass (K ⧸ E) + mass (center E) ≤ Nat.log 2 D + B := by
  have large : D < Nat.card (⊤ : Subgroup K) := by
    rw [Subgroup.card_top]
    by_contra! le
    have := (mass.le_log K).trans (Nat.log_mono_right le)
    omega
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup K)
  obtain ⟨N,M,_,_,chief,hn,hm⟩ := crossing c hD large
  have out := h.outside chief hn hm
  have heavy : B < mass (ChiefStep.sectionGroup N M) := by omega
  have := ChiefStep.section_normal (B := N) (U := M)
  have central : (QuotientGroup.mk' N).ker ≤
      centralizer ((M ⊓ centralizer (N : Set K) : Subgroup K) : Set K) := by
    rw [QuotientGroup.ker_mk']
    exact le_centralizer_iff.mp inf_le_right
  obtain ⟨accept,rate⟩ := from_central_lift (QuotientGroup.mk'_surjective N)
    chief.section_minimal (h.nonabelian heavy) (h.onto chief hn heavy) central out big
  exact ⟨_,accept.characteristic,accept,rate⟩

theorem alternative (hD : 0 < D) :
    mass K ≤ 4 * (Nat.log 2 D + B) ∨
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
      mass (K ⧸ E) + mass (center E) ≤ Nat.log 2 D + B := by
  by_cases big : 3 * (Nat.log 2 D + B) < mass K
  · exact Or.inr (h.above hD big)
  · exact Or.inl (by omega)

theorem rejected (hD : 0 < D) (none : ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) :
    mass K ≤ 3 * (Nat.log 2 D + B) := by
  by_contra! big
  obtain ⟨E,_,accept,_⟩ := h.above hD big
  exact none E inferInstance accept

theorem accepted (hD : 0 < D) {E : Subgroup K} [E.Normal] (accept : Accept E) :
    mass (K ⧸ E) + mass (center E) ≤ Nat.log 2 D + B := by
  by_cases big : 3 * (Nat.log 2 D + B) < mass K
  · obtain ⟨F,_,other,rate⟩ := h.above hD big
    obtain rfl := accept.unique other
    exact rate
  · have := Accept.split E
    have := accept.strict
    omega

end Bounds
end GI.Abelian.Heavy
