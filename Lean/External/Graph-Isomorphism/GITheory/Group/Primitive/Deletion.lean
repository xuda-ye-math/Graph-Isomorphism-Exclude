module

public import GITheory.Group.Primitive.Replacement

@[expose] public section

/-!
# Deleting points while retaining double transitivity

On the smallest admissible remaining set the pointwise stabilizer is
doubly but not triply transitive, unless only two letters remain.
Every permutation can be extended on the deleted letters throughout
the process. This avoids any numerical bound on multiple transitivity.
-/

namespace GI.Primitive

open Equiv

variable {X : Type*} {H : Subgroup (Perm X)} {S : Set X}

structure Good (H : Subgroup (Perm X)) (S : Set X) : Prop where
  pair : Nontrivial S
  extend : Extends H S
  double : Double (remaining H S)

theorem double_of_moves (h : ∀ x y u v : S, x ≠ y → u ≠ v →
    ∃ g : H, (∀ z ∉ S, g.val z = z) ∧ g.val x.val = u.val ∧ g.val y.val = v.val) :
    Double (remaining H S) := by
  intro x y u v hxy huv
  obtain ⟨g,hg,hx,hy⟩ := h x y u v hxy huv
  let l : setwise H S := ⟨g.val, belongs_setwise g.property hg⟩
  exact ⟨⟨restrict H S l, l, hg, rfl⟩, Subtype.ext hx, Subtype.ext hy⟩

theorem Good.univ [Nontrivial X] (hd : Double H) : Good H Set.univ := by
  refine ⟨?_, fun _ => ⟨1,by simp⟩, double_of_moves ?_⟩
  · obtain ⟨a,b,hab⟩ := exists_pair_ne X
    exact ⟨⟨⟨a, Set.mem_univ _⟩,⟨b, Set.mem_univ _⟩,fun h => hab (congrArg Subtype.val h)⟩⟩
  · intro x y u v hxy huv
    obtain ⟨g,hx,hy⟩ := hd (Subtype.val_injective.ne hxy) (Subtype.val_injective.ne huv)
    exact ⟨g, by simp, hx,hy⟩

namespace Good

variable (h : Good H S)
include h

theorem move (x y : S) : ∃ k : H, (∀ t ∉ S, k.val t = t) ∧ k.val x.val = y.val := by
  have := h.pair
  obtain ⟨a,ha⟩ := exists_ne x
  obtain ⟨b,hb⟩ := exists_ne y
  obtain ⟨g,hx,_⟩ := h.double ha.symm hb.symm
  obtain ⟨k,hk,he⟩ := mem_remaining.mp g.property
  exact ⟨k,hk,(he x).trans (congrArg Subtype.val hx)⟩

theorem extend_delete (z : S) : Extends H (S \ {z.val}) := by
  intro f
  obtain ⟨g,hg⟩ := h.extend f
  let w := g.val.symm (f z.val)
  have hw : w ∈ S := by
    by_contra hno
    have he : g.val w = f z.val := g.val.apply_symm_apply _
    exact hno ((f.injective ((hg w hno).symm.trans he)).symm ▸ z.property)
  obtain ⟨k,hk,he⟩ := h.move z ⟨w,hw⟩
  refine ⟨g*k, ?_⟩
  intro x hx
  change g.val (k.val x) = f x
  by_cases hxs : x ∈ S
  · have hxz : x = z.val := by_contra fun hne => hx ⟨hxs,hne⟩
    rw [hxz,he]
    exact g.val.apply_symm_apply _
  · rw [hk x hxs, hg x hxs]

theorem delete (ht : Triple (remaining H S)) (z : S) (hp : Nontrivial (S \ {z.val} : Set X)) :
    Good H (S \ {z.val}) := by
  refine ⟨hp,h.extend_delete z,double_of_moves ?_⟩
  let T := S \ {z.val}
  let j : T → S := fun x => ⟨x.val,x.property.1⟩
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun t : S => t.val) he)
  have hz (x : T) : z ≠ j x := fun he => x.property.2 (congrArg Subtype.val he.symm)
  intro x y u v hxy huv
  obtain ⟨g,hz',hx,hy⟩ := ht (show Distinct z (j x) (j y) from ⟨hz x,hz y,hj.ne hxy⟩)
    (show Distinct z (j u) (j v) from ⟨hz u,hz v,hj.ne huv⟩)
  obtain ⟨k,hk,he⟩ := mem_remaining.mp g.property
  refine ⟨k,?_,(he (j x)).trans (congrArg Subtype.val hx),
    (he (j y)).trans (congrArg Subtype.val hy)⟩
  intro a ha
  by_cases has : a ∈ S
  · have haz : a = z.val := by_contra fun hne => ha ⟨has,hne⟩
    rw [haz]
    exact (he z).trans (congrArg Subtype.val hz')
  · exact hk a has

theorem not_triple [Fintype S] (hmin : ∀ T, Good H T → T ⊆ S → S ⊆ T)
    (hn : 2 < Fintype.card S) : ¬ Triple (remaining H S) := by
  classical
  intro ht
  have := h.pair
  obtain ⟨a,b,hab⟩ := exists_pair_ne S
  have hlt : ({a,b} : Finset S).card < (Finset.univ : Finset S).card := by
    simpa [hab] using hn
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have ha : a.val ≠ z.val := fun e => hz (Subtype.ext e ▸ Finset.mem_insert_self a {b})
  have hb : b.val ≠ z.val := fun e => hz (Subtype.ext e ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b))
  have hp : Nontrivial (S \ {z.val} : Set X) :=
    ⟨⟨⟨a.val,a.property,ha⟩,⟨b.val,b.property,hb⟩,
      fun e => hab (Subtype.ext (congrArg (fun t : (S \ {z.val} : Set X) => t.val) e))⟩⟩
  exact (hmin _ (h.delete ht z hp) Set.sdiff_subset z.property).2 rfl

end Good

end GI.Primitive
