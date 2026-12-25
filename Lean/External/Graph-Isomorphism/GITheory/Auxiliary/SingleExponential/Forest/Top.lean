module

public import GITheory.Auxiliary.SingleExponential.Forest.Action

@[expose] public section

/-!
# The first moving vertices

A vertex with no active strict ancestor is fixed by the whole group.
The maximal active regions are therefore individually invariant, pairwise
disjoint, and cover every moved leaf.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] (T : Tree X)
  {u v w : Finset X} {H : Subgroup (Perm X)}

def active (H : Subgroup (Perm X)) := T.nodes.filter fun u => T.image H u ≠ ⊥

def tops (H : Subgroup (Perm X)) := (T.active H).filter fun u =>
  ∀ v ∈ T.active H, u ⊆ v → v ⊆ u

theorem mem_active : u ∈ T.active H ↔ u ∈ T.nodes ∧ T.image H u ≠ ⊥ := Finset.mem_filter

theorem mem_tops : u ∈ T.tops H ↔ u ∈ T.active H ∧
    ∀ v ∈ T.active H, u ⊆ v → v ⊆ u := Finset.mem_filter

theorem active_node (h : u ∈ T.active H) : u ∈ T.nodes := (T.mem_active.mp h).1

theorem top_node (h : u ∈ T.tops H) : u ∈ T.nodes :=
  T.active_node (T.mem_tops.mp h).1

theorem active_large (h : u ∈ T.active H) : 2 ≤ u.card :=
  Nat.lt_of_not_ge fun he => (T.mem_active.mp h).2 (T.trivial_of_small he)

theorem top_of_active (h : u ∈ T.active H) : ∃ v ∈ T.tops H, u ⊆ v := by
  let b := (T.active H).filter fun v => u ⊆ v
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image b Finset.card
    ⟨u,Finset.mem_filter.mpr ⟨h,Finset.Subset.refl _⟩⟩
  obtain ⟨hv,huv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,T.mem_tops.mpr ⟨hv,fun w hw hle => ?_⟩,huv⟩
  exact (Finset.eq_of_subset_of_card_le hle
    (hm w (Finset.mem_filter.mpr ⟨hw,huv.trans hle⟩))).ge

theorem top_disjoint : (↑(T.tops H) : Set (Finset X)).PairwiseDisjoint id := by
  intro u hu v hv hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  apply hne
  rcases T.nested _ (T.top_node hu) _ (T.top_node hv) x hx hy with h|h
  · exact Finset.Subset.antisymm h ((T.mem_tops.mp hu).2 _ (T.mem_tops.mp hv).1 h)
  exact Finset.Subset.antisymm ((T.mem_tops.mp hv).2 _ (T.mem_tops.mp hu).1 h) h

theorem top_sum (H : Subgroup (Perm X)) :
    ∑ u ∈ T.tops H, u.card ≤ Fintype.card X := by
  exact (Finset.card_biUnion (T.top_disjoint (H := H))).symm.trans_le (Finset.card_le_univ _)

theorem parent (hu : u ∈ T.nodes) (hne : u ≠ Finset.univ) :
    ∃ v ∈ T.nodes, u ∈ T.children v := by
  obtain ⟨x,_⟩ := T.inhabited _ hu
  let b := T.nodes.filter fun v => u ⊂ v
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image b Finset.card
    ⟨_,Finset.mem_filter.mpr ⟨T.root x,lt_of_le_of_ne (Finset.subset_univ _) hne⟩⟩
  obtain ⟨hv,huv⟩ := Finset.mem_filter.mp hv
  refine ⟨v,hv,T.child.mpr ⟨hu,huv,fun w hw hle hlt => ?_⟩⟩
  by_contra hn
  exact (Finset.card_lt_card hlt).not_ge (hm w (Finset.mem_filter.mpr ⟨hw,hle,hn⟩))

theorem fixed_above (ha : H ≤ T.aut) (hu : u ∈ T.nodes)
    (hh : ∀ v ∈ T.active H, ¬u ⊂ v) : ∀ g ∈ H, Stable g u := by
  intro g hg
  by_contra hn
  let b := T.nodes.filter fun w => u ⊆ w ∧ ¬ Stable g w
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image b Finset.card
    ⟨u,Finset.mem_filter.mpr ⟨hu,Finset.Subset.refl _,hn⟩⟩
  obtain ⟨hw,huw,hgw⟩ := Finset.mem_filter.mp hw
  have hnw : w ≠ Finset.univ := by
    rintro rfl
    exact hgw (fun _ => by simp)
  obtain ⟨v,hv,hwv⟩ := T.parent hw hnw
  have hl := (T.child.mp hwv).2.1
  have huv := huw.trans hl.1
  have hf : Stable g v := by
    by_contra he
    exact (Finset.card_lt_card hl).not_ge
      (hm v (Finset.mem_filter.mpr ⟨hv,huv,he⟩))
  have he : T.image H v = ⊥ := by
    by_contra hne
    exact hh v (T.mem_active.mpr ⟨hv,hne⟩) ⟨huv,fun h => hl.2 (h.trans huw)⟩
  exact hgw ((T.quiet ha).mp he _ hg hf _ hwv)

theorem top_fixed (ha : H ≤ T.aut) (hu : u ∈ T.tops H) :
    ∀ g ∈ H, Stable g u :=
  T.fixed_above ha (T.top_node hu) fun _ hv he => he.2 ((T.mem_tops.mp hu).2 _ hv he.1)

theorem top_covers (ha : H ≤ T.aut) {g : Perm X} (hg : g ∈ H) {x : X} (hx : g x ≠ x) :
    ∃ u ∈ T.tops H, x ∈ u := by
  by_contra hn
  apply hx
  have h : ∀ v ∈ T.active H, ¬({x} : Finset X) ⊂ v := by
    intro v hv hl
    obtain ⟨u,hu,hvu⟩ := T.top_of_active hv
    exact hn ⟨u,hu,hvu (Finset.singleton_subset_iff.mp hl.1)⟩
  exact Finset.mem_singleton.mp ((T.fixed_above ha (T.leaf x) h g hg x).mpr
    (Finset.mem_singleton_self _))

end GI.Auxiliary.SingleExponential.Forest.Tree
