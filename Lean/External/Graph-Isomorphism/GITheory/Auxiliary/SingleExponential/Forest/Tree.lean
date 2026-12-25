module

public import GITheory.Auxiliary.SingleExponential.Forest.Move

@[expose] public section

/-!
# A retained laminar tree

A vertex is the nonempty set of leaves below it. The finite laminar family
records the root and the leaves, and covers in the inclusion order give
the child relation. On the empty letter set the family is empty.
-/

namespace GI.Auxiliary.SingleExponential.Forest

structure Tree (X : Type*) [Fintype X] where
  nodes : Finset (Finset X)
  inhabited : ∀ u ∈ nodes, u.Nonempty
  root : ∀ _ : X, Finset.univ ∈ nodes
  leaf : ∀ x, {x} ∈ nodes
  nested : ∀ u ∈ nodes, ∀ v ∈ nodes, ∀ x ∈ u, x ∈ v → u ⊆ v ∨ v ⊆ u

namespace Tree

variable {X : Type*} [Fintype X] [DecidableEq X]

def star (X : Type*) [Fintype X] [DecidableEq X] : Tree X where
  nodes := Finset.univ.filter fun u =>
    (u = Finset.univ ∧ 0 < u.card) ∨ ∃ x : X, u = {x}
  inhabited := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with h|⟨x,rfl⟩
    · exact Finset.card_pos.mp h.2
    exact Finset.singleton_nonempty _
  root x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl
    ⟨rfl,Finset.card_pos.mpr ⟨x,Finset.mem_univ _⟩⟩⟩
  leaf x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨x,rfl⟩⟩
  nested u hu v _ x hx hy := by
    rcases (Finset.mem_filter.mp hu).2 with ⟨rfl,_⟩|⟨y,rfl⟩
    · exact .inr (Finset.subset_univ _)
    exact .inl (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp hx) ▸ hy))

variable (T : Tree X) {u v w : Finset X}

def children (u : Finset X) := T.nodes.filter fun v => v ⊂ u ∧
  ∀ w ∈ T.nodes, v ⊆ w → w ⊂ u → w ⊆ v

@[simp] theorem child :
    v ∈ T.children u ↔ v ∈ T.nodes ∧ v ⊂ u ∧
      ∀ w ∈ T.nodes, v ⊆ w → w ⊂ u → w ⊆ v := Finset.mem_filter

theorem below (hv : v ∈ T.nodes) (h : v ⊂ u) :
    ∃ w ∈ T.children u, v ⊆ w := by
  let s := T.nodes.filter fun w => v ⊆ w ∧ w ⊂ u
  obtain ⟨w,hw,hm⟩ := Finset.exists_max_image s Finset.card
    ⟨v,Finset.mem_filter.mpr ⟨hv,Finset.Subset.refl _,h⟩⟩
  obtain ⟨hw,hvw,hwu⟩ := Finset.mem_filter.mp hw
  refine ⟨w,T.child.mpr ⟨hw,hwu,fun t ht hwt htu => ?_⟩,hvw⟩
  exact (Finset.eq_of_subset_of_card_le hwt
    (hm t (Finset.mem_filter.mpr ⟨ht,hvw.trans hwt,htu⟩))).ge

theorem cover {x : X} (hx : x ∈ u) (hu : 2 ≤ u.card) :
    ∃ v ∈ T.children u, x ∈ v := by
  have h : ({x} : Finset X) ⊂ u := ⟨Finset.singleton_subset_iff.mpr hx,fun he => by
    have := Finset.card_le_card he
    rw [Finset.card_singleton] at this
    omega⟩
  obtain ⟨v,hv,he⟩ := T.below (T.leaf x) h
  exact ⟨v,hv,Finset.singleton_subset_iff.mp he⟩

theorem disjoint :
    (↑(T.children u) : Set (Finset X)).PairwiseDisjoint id := by
  intro v hv w hw hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hv,hvu,hmv⟩ := T.child.mp hv
  obtain ⟨hw,hwu,hmw⟩ := T.child.mp hw
  apply hne
  rcases T.nested v hv w hw x hx hy with h|h
  · exact Finset.Subset.antisymm h (hmv _ hw h hwu)
  exact Finset.Subset.antisymm (hmw _ hv h hvu) h

theorem sum_children (hu : 2 ≤ u.card) : ∑ v ∈ T.children u, v.card = u.card := by
  have h : (T.children u).biUnion id = u := by
    ext x
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨v,hv,hx⟩ => (T.child.mp hv).2.1.1 hx,fun hx => T.cover hx hu⟩
  exact (Finset.card_biUnion T.disjoint).symm.trans (congrArg Finset.card h)

theorem arity (hu : 2 ≤ u.card) : 2 ≤ (T.children u).card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le hu)
  obtain ⟨v,hv,_⟩ := T.cover hx hu
  obtain ⟨y,hy,hny⟩ := Finset.exists_of_ssubset (T.child.mp hv).2.1
  obtain ⟨w,hw,hyw⟩ := T.cover hy hu
  exact Finset.one_lt_card.mpr ⟨v,hv,w,hw,fun e => hny (e.symm ▸ hyw)⟩

theorem small (hu : u.card ≤ 1) : T.children u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have := Finset.card_pos.mpr (T.inhabited _ (T.child.mp hv).1)
  have := Finset.card_lt_card (T.child.mp hv).2.1
  omega

end Tree
end GI.Auxiliary.SingleExponential.Forest
