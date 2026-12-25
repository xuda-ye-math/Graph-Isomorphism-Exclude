module

public import GITheory.Auxiliary.SingleExponential.Forest.Step

@[expose] public section

/-!
# Inserting unions of children

A proper union of at least two siblings is compatible with every old
vertex. Two such insertions can conflict only when they have the same
parent. This description applies both to invariant block refinements and
to the two halves of a large supported action.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {p q r s u v : Finset X} {x : X}

structure Patch (T : Tree X) (p r : Finset X) : Prop where
  parent : p ∈ T.nodes
  below : r ⊂ p
  spread : ∀ v ∈ T.children p, ¬r ⊆ v
  full : ∀ v ∈ T.children p, ∀ x ∈ v, x ∈ r → v ⊆ r

namespace Patch

theorem new (h : T.Patch p r) : r ∉ T.nodes := by
  intro hr
  obtain ⟨v,hv,he⟩ := T.below hr h.below
  exact h.spread _ hv he

theorem inside (h : T.Patch p r) (hu : u ∈ T.nodes) (hx : x ∈ r) (hy : x ∈ u) :
    u ⊆ r ∨ p ⊆ u := by
  rcases T.nested _ hu _ h.parent _ hy (h.below.1 hx) with hle|hle
  · by_cases he : p ⊆ u
    · exact .inr he
    obtain ⟨v,hv,huv⟩ := T.below hu ⟨hle,he⟩
    exact .inl (huv.trans (h.full _ hv _ (huv hy) hx))
  exact .inr hle

theorem compatible (h : T.Patch p r) (k : T.Patch q s) (hx : x ∈ r) (hy : x ∈ s) :
    p = q ∨ r ⊆ s ∨ s ⊆ r := by
  rcases h.inside k.parent hx (k.below.1 hy) with hle|hle
  · exact .inr (.inr (k.below.1.trans hle))
  rcases k.inside h.parent hy (h.below.1 hx) with he|he
  · exact .inr (.inl (h.below.1.trans he))
  exact .inl (Finset.Subset.antisymm hle he)

theorem move (h : T.Patch p r) {g : Perm X} (hg : g ∈ T.aut) :
    T.Patch (regions X g p) (regions X g r) := by
  refine ⟨T.mem_aut.mp hg _ h.parent,
    ⟨(move_subset g).mpr h.below.1,fun e => h.below.2 ((move_subset g).mp e)⟩,?_,?_⟩
  · intro v hv he
    have hy := T.transport_child (T.aut.inv_mem hg) hv
    rw [map_inv,Perm.inv_def,symm_apply_apply] at hy
    exact h.spread _ hy (fun x hx => mem_move.mpr (he (move_mem.mpr hx)))
  intro v hv x hx hy
  have hv' := T.transport_child (T.aut.inv_mem hg) hv
  rw [map_inv,Perm.inv_def,symm_apply_apply] at hv'
  intro y hxy
  apply mem_move.mpr
  have hs : g.symm x ∈ regions X g⁻¹ v := mem_move.mpr (by simpa [Perm.inv_def] using hx)
  exact h.full _ hv' _ hs (mem_move.mp hy) (mem_move.mpr (by simpa [Perm.inv_def] using hxy))

end Patch

theorem separate_children (T : Tree X) (p : Finset X) : Separate (T.children p) :=
  ⟨fun _ hu => T.inhabited _ (T.child.mp hu).1,T.disjoint⟩

theorem patch_of_children (hp : p ∈ T.nodes) {A : Finset (Finset X)}
    (ha : A ⊂ T.children p) (hc : 2 ≤ A.card) : T.Patch p (A.biUnion id) := by
  have hs : A.biUnion id ⊆ p := by
    intro x hx
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.mp hx
    exact (T.child.mp (ha.1 hv)).2.1.1 he
  have hm (v : Finset X) (hv : v ∈ T.children p) (x : X) (hx : x ∈ v)
      (hy : x ∈ A.biUnion id) : v ∈ A := by
    obtain ⟨w,hw,he⟩ := Finset.mem_biUnion.mp hy
    by_contra hn
    exact Finset.disjoint_left.mp (T.disjoint hv (ha.1 hw) (fun h => hn (h.symm ▸ hw))) hx he
  refine ⟨hp,⟨hs,?_⟩,?_,fun v hv x hx hy y he =>
    Finset.mem_biUnion.mpr ⟨v,hm v hv x hx hy,he⟩⟩
  · intro e
    apply ha.2
    intro v hv
    obtain ⟨x,hx⟩ := (T.separate_children p).nonempty _ hv
    exact hm _ hv _ hx (e ((T.child.mp hv).2.1.1 hx))
  intro v hv e
  have hs : A ⊆ {v} := by
    intro w hw
    apply Finset.mem_singleton.mpr
    by_contra hn
    obtain ⟨x,hx⟩ := (T.separate_children p).nonempty _ (ha.1 hw)
    exact Finset.disjoint_left.mp (T.disjoint (ha.1 hw) hv hn)
      hx (e (Finset.mem_biUnion.mpr ⟨w,hw,hx⟩))
  have := Finset.card_le_card hs
  rw [Finset.card_singleton] at this
  omega

end GI.Auxiliary.SingleExponential.Forest.Tree
