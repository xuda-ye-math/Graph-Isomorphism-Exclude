module

public import GITheory.Auxiliary.SingleExponential.Forest.Patch

@[expose] public section

/-!
# Simultaneous invariant insertion

Keep every old node and add a finite laminar family of patches. Every
patch has an active old parent. No idle parent's child set can change.
Choosing the patches equivariantly gives an invariant retained tree for
the new subgroup.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H K : Subgroup (Perm X)} {A : Finset (Finset X)} {u v : Finset X}

structure Insertion (T : Tree X) (H : Subgroup (Perm X)) (A : Finset (Finset X)) : Prop where
  patch : ∀ r ∈ A, ∃ p ∈ T.active H, T.Patch p r
  laminar : ∀ r ∈ A, ∀ s ∈ A, ∀ x ∈ r, x ∈ s → r ⊆ s ∨ s ⊆ r

namespace Insertion

variable (d : T.Insertion H A)

include d in
theorem occupied (hu : u ∈ A) : u.Nonempty := by
  obtain ⟨p,hp,h⟩ := d.patch _ hu
  obtain ⟨v,hv⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le
    (T.arity (T.active_large hp)))
  exact Finset.nonempty_iff_ne_empty.mpr (fun he =>
    h.spread _ hv (he.symm ▸ Finset.empty_subset _))

include d in
theorem compare (hu : u ∈ A) (hv : v ∈ T.nodes) {x : X} (hx : x ∈ u) (hy : x ∈ v) :
    u ⊆ v ∨ v ⊆ u := by
  obtain ⟨p,_,h⟩ := d.patch _ hu
  exact (h.inside hv hx hy).elim .inr (fun e => .inl (h.below.1.trans e))

def extend : Tree X where
  nodes := T.nodes ∪ A
  inhabited u hu := (Finset.mem_union.mp hu).elim (T.inhabited u) d.occupied
  root x := Finset.mem_union_left _ (T.root x)
  leaf x := Finset.mem_union_left _ (T.leaf x)
  nested := by
    intro u hu v hv x hx hy
    rcases Finset.mem_union.mp hu with hu|hu <;> rcases Finset.mem_union.mp hv with hv|hv
    · exact T.nested _ hu _ hv x hx hy
    · exact (d.compare hv hu hy hx).symm
    · exact d.compare hu hv hx hy
    exact d.laminar _ hu _ hv x hx hy

theorem old (hu : u ∈ T.nodes) : u ∈ d.extend.nodes := Finset.mem_union_left _ hu

theorem added (hu : u ∈ A) : u ∈ d.extend.nodes := Finset.mem_union_right _ hu

theorem strict (ha : A.Nonempty) : d.extend.nodes ≠ T.nodes := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨p,_,h⟩ := d.patch _ hr
  exact fun e => h.new (e ▸ d.added hr)

theorem unchanged (hu : u ∈ T.nodes) (he : T.image H u = ⊥) :
    d.extend.children u = T.children u := by
  have hold {v : Finset X} (hv : v ∈ d.extend.children u) : v ∈ T.nodes := by
    obtain ⟨hv,hvu,hm⟩ := d.extend.child.mp hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact hv
    obtain ⟨p,hp,h⟩ := d.patch _ hv
    obtain ⟨x,hx⟩ := d.occupied hv
    rcases h.inside hu hx (hvu.1 hx) with hle|hle
    · exact False.elim (hvu.2 hle)
    have hne : p ≠ u := fun e => (T.mem_active.mp hp).2 (e.symm ▸ he)
    exact False.elim (h.below.2 (hm _ (d.old h.parent) h.below.1 (lt_of_le_of_ne hle hne)))
  have hle : d.extend.children u ⊆ T.children u := by
    intro v hv
    obtain ⟨_,hvu,hm⟩ := d.extend.child.mp hv
    exact T.child.mpr ⟨hold hv,hvu,fun w hw => hm w (d.old hw)⟩
  refine Finset.Subset.antisymm hle ?_
  intro v hv
  obtain ⟨hv,hvu,hm⟩ := T.child.mp hv
  obtain ⟨w,hw,hvw⟩ := d.extend.below (d.old hv) hvu
  have heq := Finset.Subset.antisymm hvw (hm w (hold hw) hvw (d.extend.child.mp hw).2.1)
  exact heq.symm ▸ hw

theorem refinement (h : K ≤ H) : T.Refines H d.extend K :=
  ⟨h,fun _ => d.old,fun _ => d.unchanged⟩

theorem valid (ha : K ≤ T.aut) (h : ∀ g ∈ K, ∀ u ∈ A, regions X g u ∈ A) :
    K ≤ d.extend.aut := by
  intro g hg
  apply d.extend.mem_aut.mpr
  intro u hu
  exact (Finset.mem_union.mp hu).elim
    (fun e => d.old (T.mem_aut.mp (ha hg) _ e)) (fun e => d.added (h _ hg _ e))

end Insertion
end GI.Auxiliary.SingleExponential.Forest.Tree
