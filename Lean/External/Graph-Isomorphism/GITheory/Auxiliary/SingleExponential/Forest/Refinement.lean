module

public import GITheory.Auxiliary.SingleExponential.Forest.Top

@[expose] public section

/-!
# Legal refinements of a retained tree

A supplied cut keeps every vertex. More generally a refinement can insert
vertices only below previously active parents. Once a local action is
trivial its child set is frozen. Every new active region lies below an
old top, and every old parent with a new child set accounts for a distinct
insertion.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Refines (T : Tree X) (H : Subgroup (Perm X)) (U : Tree X)
    (K : Subgroup (Perm X)) : Prop where
  group : K ≤ H
  retained : T.nodes ⊆ U.nodes
  frozen : ∀ v ∈ T.nodes, T.image H v = ⊥ → U.children v = T.children v

variable {T U V : Tree X} {H K L : Subgroup (Perm X)} {u v : Finset X}

namespace Refines

theorem cut (T : Tree X) (h : K ≤ H) : T.Refines H T K :=
  ⟨h,Finset.Subset.refl _,fun _ _ _ => rfl⟩

variable (h : T.Refines H U K)
include h

theorem silent (hu : u ∈ T.nodes) (he : T.image H u = ⊥) : U.image K u = ⊥ := by
  unfold image
  rw [h.frozen _ hu he]
  exact bot_unique ((look_mono h.group).trans he.le)

theorem trans (h' : U.Refines K V L) : T.Refines H V L :=
  ⟨h'.group.trans h.group,h.retained.trans h'.retained,
    fun _ hu he => (h'.frozen _ (h.retained hu) (h.silent hu he)).trans (h.frozen _ hu he)⟩

theorem old_ancestor (hv : v ∈ U.active K) : ∃ u ∈ T.tops H, v ⊆ u := by
  have hv' := U.active_node hv
  obtain ⟨x,_⟩ := U.inhabited v hv'
  let s := T.nodes.filter fun u => v ⊆ u
  obtain ⟨w,hw,hm⟩ := Finset.exists_min_image s Finset.card
    ⟨_,Finset.mem_filter.mpr ⟨T.root x,Finset.subset_univ v⟩⟩
  obtain ⟨hw,hvw⟩ := Finset.mem_filter.mp hw
  have ha : w ∈ T.active H := by
    refine T.mem_active.mpr ⟨hw,fun he => ?_⟩
    by_cases hne : v = w
    · exact (U.mem_active.mp hv).2 (hne.symm ▸ h.silent hw he)
    obtain ⟨z,hz,hvz⟩ := U.below hv' (lt_of_le_of_ne hvw hne)
    rw [h.frozen _ hw he] at hz
    obtain ⟨hz,hzw,_⟩ := T.child.mp hz
    exact (Finset.card_lt_card hzw).not_ge (hm z (Finset.mem_filter.mpr ⟨hz,hvz⟩))
  obtain ⟨u,hu,hwu⟩ := T.top_of_active ha
  exact ⟨u,hu,hvw.trans hwu⟩

theorem new_child (he : U.children u ≠ T.children u) :
    ∃ v ∈ U.children u, v ∉ T.nodes := by
  by_contra! hn
  have hle : U.children u ⊆ T.children u := by
    intro v hv
    obtain ⟨_,hvu,hm⟩ := U.child.mp hv
    exact T.child.mpr ⟨hn _ hv,hvu,fun w hw => hm w (h.retained hw)⟩
  refine he (Finset.Subset.antisymm hle ?_)
  intro v hv
  obtain ⟨hv,hvu,hm⟩ := T.child.mp hv
  obtain ⟨w,hw,hvw⟩ := U.below (h.retained hv) hvu
  have heq := Finset.Subset.antisymm hvw (hm w (hn _ hw) hvw (U.child.mp hw).2.1)
  exact heq.symm ▸ hw

end Refines

def changed (T U : Tree X) := T.nodes.filter fun v => U.children v ≠ T.children v

theorem Refines.changed_count (h : T.Refines H U K) :
    (T.changed U).card ≤ (U.nodes \ T.nodes).card := by
  choose f hf hn using fun u hu => h.new_child (u := u)
    (Finset.mem_filter.mp (show u ∈ T.changed U from hu)).2
  apply Finset.card_le_card_of_injOn (fun x : Finset X =>
    if h : x ∈ T.changed U then f x h else ∅)
  · intro u hu
    change u ∈ T.changed U at hu
    simp only [dite_eq_left hu]
    exact Finset.mem_sdiff.mpr ⟨(U.child.mp (hf u hu)).1,hn u hu⟩
  intro u hu v hv he
  change u ∈ T.changed U at hu
  change v ∈ T.changed U at hv
  simp only [dite_eq_left hu,dite_eq_left hv] at he
  exact U.unique_parent (h.retained (Finset.mem_filter.mp hu).1)
    (h.retained (Finset.mem_filter.mp hv).1) (hf u hu) (he.symm ▸ hf v hv)

end GI.Auxiliary.SingleExponential.Forest.Tree
