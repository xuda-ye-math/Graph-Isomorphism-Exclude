module

public import GITheory.Auxiliary.SingleExponential.Forest.Refinement

@[expose] public section

/-!
# The local part of the normalization potential

A frozen vertex retains the credit for its entire excess arity.
A parity bit can be lost on a newly inserted vertex or on an old parent
whose children changed. Two units per insertion pay for those two
possibilities. The third unit makes every insertion strictly decreasing.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]
  (T : Tree X) (H : Subgroup (Perm X))

def idle := T.nodes.filter fun u => T.image H u = ⊥

def odd := T.nodes.filter fun u => ¬T.image H u ≤ alternatingGroup (T.children u)

def credit := ∑ u ∈ T.idle H, T.excess u

def localBank := 194 * (Fintype.card X - T.credit H) +
  3 * (2 * Fintype.card X - T.nodes.card) + (T.odd H).card

theorem credit_le : T.credit H ≤ Fintype.card X :=
  (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans T.total

theorem local_cap : T.localBank H ≤ 202 * Fintype.card X := by
  have h : (T.odd H).card ≤ T.nodes.card := Finset.card_le_card (Finset.filter_subset _ _)
  have := T.count
  unfold localBank
  omega

variable {T H} {U : Tree X} {K : Subgroup (Perm X)} {p q : Finset (Finset X)}

namespace Refines

variable (h : T.Refines H U K)
include h

theorem idle_le : T.idle H ⊆ U.idle K := by
  intro u hu
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨h.retained hu,h.silent hu he⟩

theorem credit_gain (hp : p ⊆ T.active H) (he : p ⊆ U.idle K) :
    T.credit H + (∑ u ∈ p, U.excess u) ≤ U.credit K := by
  have hd : Disjoint (T.idle H) p := Finset.disjoint_left.mpr fun _ hu hv =>
    (T.mem_active.mp (hp hv)).2 (Finset.mem_filter.mp hu).2
  have hs : T.credit H = ∑ u ∈ T.idle H, U.excess u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hu,hq⟩ := Finset.mem_filter.mp hu
    rw [excess,excess,h.frozen _ hu hq]
  rw [hs,← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset (Finset.union_subset h.idle_le he)

theorem odd_gain (hq : q ⊆ T.odd H) (hd : Disjoint q (U.odd K)) :
    (U.odd K).card + q.card ≤ (T.odd H).card + 2 * (U.nodes \ T.nodes).card := by
  have hh : U.odd K ⊆ (T.odd H \ q) ∪ T.changed U ∪ (U.nodes \ T.nodes) := by
    intro u hu
    obtain ⟨hu',he⟩ := Finset.mem_filter.mp hu
    by_cases hv : u ∈ T.nodes
    · apply Finset.mem_union_left
      by_cases hc : U.children u = T.children u
      · apply Finset.mem_union_left
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hv,fun ha => he ?_⟩,fun hm => Finset.disjoint_left.mp hd hm hu⟩
        unfold image
        rw [hc]
        exact (look_mono h.group).trans ha
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hc⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu',hv⟩)
  have := Finset.card_le_card hh
  have := Finset.card_union_le (T.odd H \ q) (T.changed U)
  have := Finset.card_union_le ((T.odd H \ q) ∪ T.changed U) (U.nodes \ T.nodes)
  have := Finset.card_sdiff_add_card_eq_card hq
  have := h.changed_count
  omega

theorem local_drop (hp : p ⊆ T.active H) (he : p ⊆ U.idle K)
    (hq : q ⊆ T.odd H) (hd : Disjoint q (U.odd K)) :
    U.localBank K + (U.nodes \ T.nodes).card +
      194 * (∑ u ∈ p, U.excess u) + q.card ≤ T.localBank H := by
  have := h.credit_gain hp he
  have := h.odd_gain hq hd
  have := U.credit_le K
  have := U.count
  have := Finset.card_sdiff_add_card_eq_card h.retained
  unfold localBank
  omega

theorem local_mono : U.localBank K + (U.nodes \ T.nodes).card ≤ T.localBank H := by
  simpa using h.local_drop (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.empty_subset _) (by simp)

end Refines
end GI.Auxiliary.SingleExponential.Forest.Tree
