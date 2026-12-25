module

public import GITheory.Table.Label.Decode

@[expose] public section

/-!
# Testing disjoint triples inside an unlabelled group

Commuting three-cycles have disjoint or equal supports. Equality of
supports means equality of the cycles up to inversion. The test
therefore uses only comparison, multiplication and inversion.
-/

namespace GI.Tables.Fixed.Recognition

open Equiv

variable {X : Type} [Fintype X] [DecidableEq X] {a b : Perm X}

theorem same_of_first (ha : a.IsThreeCycle) (hb : b.IsThreeCycle)
    (he : a.support = b.support) {x : X} (hx : x ∈ a.support) (h : a x = b x) : a = b := by
  have hy : x ∈ b.support := he ▸ hx
  have hf := ha.support_eq_iff_mem_support.mpr hx
  have hm : a (a x) ∈ b.support := by rw [← he,hf]; simp
  rw [hb.support_eq_iff_mem_support.mpr hy] at hm
  have hn := ha.nodup_iff_mem_support.mpr hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  simp only [List.nodup_cons,List.mem_cons] at hn
  have hk : a (a x) = b (b x) := by grind
  rw [ha.eq_swap_mul_swap_iff_mem_support.mpr hx,hb.eq_swap_mul_swap_iff_mem_support.mpr hy,hk,h]

theorem same_or_inverse (ha : a.IsThreeCycle) (hb : b.IsThreeCycle)
    (he : a.support = b.support) : a = b ∨ a = b⁻¹ := by
  obtain ⟨x,hx⟩ := ha.isCycle.nonempty_support
  have hy : x ∈ b.support := he ▸ hx
  have hm : a x ∈ b.support := by rw [← he,Perm.apply_mem_support]; exact hx
  rw [hb.support_eq_iff_mem_support.mpr hy] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact ((Perm.mem_support.mp hx) h).elim
  · exact Or.inl (same_of_first ha hb he hx h)
  · apply Or.inr
    apply same_of_first ha hb.inv (by rwa [Perm.support_inv]) hx
    apply b.injective
    rw [h,show b (b⁻¹ x) = x from b.apply_symm_apply _]
    change (b * (b * b)) x = x
    rw [← pow_two,← pow_succ',show 2+1=3 from rfl,← hb.orderOf,pow_orderOf_eq_one,Perm.one_apply]

theorem invariant (ha : a.IsThreeCycle) (hb : b.IsThreeCycle)
    (h : ∀ x ∈ a.support, b x ∈ a.support) : Commute a b := by
  by_cases hd : Disjoint a.support b.support
  · exact (Perm.disjoint_iff_disjoint_support.mpr hd).commute
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
  have hs : b.support ⊆ a.support := by
    rw [hb.support_eq_iff_mem_support.mpr hy]
    exact Finset.insert_subset hx (Finset.insert_subset (h _ hx)
      (Finset.singleton_subset_iff.mpr (h _ (h _ hx))))
  have he := Finset.eq_of_subset_of_card_le hs (by rw [ha.card_support,hb.card_support])
  rcases same_or_inverse ha hb he.symm with rfl | rfl
  · rfl
  · exact (Commute.refl _).inv_left

def Apart {T : Type} [Group T] (g h : T) := g * h = h * g ∧ g ≠ h ∧ g ≠ h⁻¹

instance {T : Type} [Group T] [DecidableEq T] (g h : T) : Decidable (Apart g h) := by
  unfold Apart
  infer_instance

theorem apart_iff (ha : a.IsThreeCycle) (hb : b.IsThreeCycle) :
    Apart a b ↔ Disjoint a.support b.support := by
  constructor
  · rintro ⟨hc,hn,hi⟩
    by_contra hd
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp hd
    have hm := Perm.mem_support_iff_of_commute (show Commute a b from hc)
    have hs : a.support ⊆ b.support := by
      rw [ha.support_eq_iff_mem_support.mpr hx]
      exact Finset.insert_subset hy (Finset.insert_subset ((hm _).mpr hy)
        (Finset.singleton_subset_iff.mpr ((hm _).mpr ((hm _).mpr hy))))
    have he := Finset.eq_of_subset_of_card_le hs (by rw [ha.card_support,hb.card_support])
    exact hi ((same_or_inverse ha hb he).resolve_left hn)
  · intro hd
    have hn : a.support ≠ b.support := by
      obtain ⟨x,hx⟩ := ha.isCycle.nonempty_support
      exact fun he => Finset.disjoint_left.mp hd hx (he ▸ hx)
    exact ⟨(Perm.disjoint_iff_disjoint_support.mpr hd).commute,
      fun h => hn (by rw [h]),fun h => hn (by rw [h,Perm.support_inv])⟩

end GI.Tables.Fixed.Recognition
