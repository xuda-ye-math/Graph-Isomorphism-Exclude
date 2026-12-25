module

public import GITheory.Auxiliary.SingleExponential.Forest.Insert
public import GITheory.Auxiliary.SingleExponential.Coloring.Atoms
public import GITheory.Group.Simple.Orbits

@[expose] public section

/-!
# Refinement by one local block

A nontrivial action which is not primitive has an invariant relation
other than equality or the universal relation. Choose one class of at
least two children. It is a proper block. Inserting only its translates
is enough to progress, including for intransitive actions.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Primitive GI.Position.Batches.Mixed

theorem block_of_imprimitive {Y : Type*} [Fintype Y] {Q : Subgroup (Perm Y)}
    (hq : Q ≠ ⊥) (hn : ¬(action Q).Primitive) :
    ∃ A : Finset Y, 2 ≤ A.card ∧ A ≠ Finset.univ ∧ Coloring.Block Q A := by
  classical
  have : Nontrivial Q := Q.bot_or_nontrivial.resolve_left hq
  obtain ⟨r,hr,hb,ht⟩ := (RightAction.primitive_or_partition (ρ := action Q)
    (MonoidHom.id Q) Function.surjective_id (by
      rw [action,RightAction.toPerm_ofPerm,Q.subtype.ker_eq_bot Q.subtype_injective]
      exact bot_le)).resolve_left hn
  have hh : ¬∀ x y, r x y → x = y := fun h =>
    hb (Setoid.ext fun x y => ⟨h x y,fun e => by
      change x = y at e
      subst y
      exact r.refl x⟩)
  push Not at hh
  obtain ⟨x,y,he,hxy⟩ := hh
  let A := Finset.univ.filter fun z => r x z
  have hm (z : Y) : z ∈ A ↔ r x z := by simp [A]
  refine ⟨A,Finset.one_lt_card.mpr ⟨x,(hm x).mpr (r.refl x),y,(hm y).mpr he,hxy⟩,?_,?_⟩
  · intro hu
    have hall (z : Y) := (hm z).mp (hu.symm ▸ Finset.mem_univ z)
    exact ht (Setoid.eq_top_iff.mpr fun u v => r.trans (r.symm (hall u)) (hall v))
  intro g hg u hu hgu z
  let k : Q := ⟨g,hg⟩
  have hi : r u z ↔ r (g u) (g z) := by
    refine ⟨fun he => hr he k⁻¹,fun h => ?_⟩
    have h' : r (g.symm (g u)) (g.symm (g z)) := hr h k
    simpa using h'
  rw [hm,hm]
  exact ⟨fun e => r.trans ((hm _).mp hu)
    (hi.mpr (r.trans (r.symm ((hm _).mp hgu)) e)),
    fun e => r.trans ((hm _).mp hgu) (hi.mp (r.trans (r.symm ((hm _).mp hu)) e))⟩

namespace Tree

variable {X : Type*} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {u : Finset X}

def join (A : Finset (T.children u)) := A.biUnion Subtype.val

theorem join_patch (hu : u ∈ T.nodes) {A : Finset (T.children u)} (hc : 2 ≤ A.card)
    (hne : A ≠ Finset.univ) : T.Patch u (join A) := by
  let e : T.children u ↪ Finset X := ⟨Subtype.val,Subtype.val_injective⟩
  have hs : A.map e ⊂ T.children u := by
    refine ⟨?_,fun h => hne (Finset.eq_univ_of_forall fun x => ?_)⟩
    · intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hy
      exact z.property
    exact (Finset.mem_map' e).mp (h x.property)
  have he : join A = (A.map e).biUnion id := by
    ext x
    simp [join,e]
  rw [he]
  exact patch_of_children hu hs (by rwa [Finset.card_map])

theorem join_block (ha : H ≤ T.aut) {A : Finset (T.children u)}
    (hb : Coloring.Block (T.image H u) A) {g : Perm X} (hg : g ∈ H)
    (hu : Stable g u) {x : X} (hx : x ∈ join A) (hy : g x ∈ join A) :
    Stable g (join A) := by
  let k : scope u (T.children u) := ⟨g,T.in_scope (ha hg) hu⟩
  let z := observe u (T.children u) k
  have hz : z ∈ T.image H u := ⟨k,hg,rfl⟩
  obtain ⟨v,hv,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨w,hw,hy⟩ := Finset.mem_biUnion.mp hy
  have he : z v = w := by
    by_contra hn
    exact Finset.disjoint_left.mp (T.disjoint (z v).property w.property
      (fun e => hn (Subtype.ext e))) (show g x ∈ (z v).val from move_mem.mpr hx) hy
  have hs := hb z hz v hv (he.symm ▸ hw)
  apply move_eq.mp
  apply move_eq_of_mem
  intro y hy
  obtain ⟨v,hv,hy⟩ := Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨z v,(hs v).mpr hv,show g y ∈ (z v).val from move_mem.mpr hy⟩

end Tree
end GI.Auxiliary.SingleExponential.Forest
