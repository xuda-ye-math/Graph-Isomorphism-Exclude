module

public import GITheory.Group.Semisimple.Growth

@[expose] public section

/-!
# Telescoping the cost of adjoining conjugates

The extra list is measured by the number of tuples it could become
under an automorphism fixing the class representative. Even when the
length is unbounded, this cost is a fixed power of the index.
-/

namespace GI.Simple

open Subgroup
variable {T H : Type*} [Group T] [Group H] [Finite T] [IsSimpleGroup T]
variable {f : H →* T} {t : T} {b : ℕ}

theorem IndexPays.adjoin (h : IndexPays f t b) (ht : t ≠ 1)
    (hf : f.range ≠ ⊥) (K : Subgroup T) (hk : f.range ≤ K) :
    ∃ s : List T, (∀ x ∈ s, x ∈ conjugatesOf t) ∧ K ⊔ listGroup s = ⊤ ∧
      (conjugatesOf t).ncard ^ s.length ≤ K.index ^ b := by
  by_cases htop : K = ⊤
  · exact ⟨[],by simp,by rw [htop,top_sup_eq],by simp [htop]⟩
  obtain ⟨x,hx,hlt,hcost⟩ := h.step ht hf K hk htop
  obtain ⟨s,hs,hg,hb⟩ := h.adjoin ht hf _ (hk.trans hlt.le)
  refine ⟨[x] ++ s,?_,by rw [listGroup_append,← sup_assoc,hg],?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact (List.mem_singleton.mp hy).symm ▸ hx
    · exact hs y hy
  rw [List.length_append,pow_add,List.length_singleton,pow_one]
  exact (Nat.mul_le_mul hcost hb).trans_eq (by rw [← mul_pow,relIndex_mul_index hlt.le])
termination_by K.index
decreasing_by exact index_strictAnti hlt

theorem IndexPays.extend (h : IndexPays f t b) (ht : t ≠ 1)
    (hf : f.range ≠ ⊥) {r : List H} (hr : listGroup r = ⊤) :
    ∃ s : List T, (∀ x ∈ s, x ∈ conjugatesOf t) ∧
      listGroup (r.map f ++ s) = ⊤ ∧ (conjugatesOf t).ncard ^ s.length ≤ Nat.card T ^ b := by
  obtain ⟨s,hs,hg,hb⟩ := h.adjoin ht hf f.range le_rfl
  refine ⟨s,hs,?_,hb.trans (Nat.pow_le_pow_left ?_ _)⟩
  · rwa [listGroup_append,listGroup_map,hr,Subgroup.map_top]
  · exact Nat.le_of_dvd Nat.card_pos f.range.index_dvd_card

end GI.Simple
