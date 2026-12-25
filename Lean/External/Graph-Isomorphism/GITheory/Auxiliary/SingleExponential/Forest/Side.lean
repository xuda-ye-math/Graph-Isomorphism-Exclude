module

public import GITheory.Auxiliary.SingleExponential.Forest.Bisect

@[expose] public section

/-!
# Selecting a half of an aligned class

One subset of the reference children determines the chosen half in
every member. Stabilizing the subset costs at most one bit per reference
child, independently of the number of aligned members.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

theorem setwise_index {G I : Type} [Group G] [Fintype I] (p : G →* Perm I) (s : Finset I) :
    ((Primitive.setwise ⊤ s).comap p).index ≤ 2 ^ Fintype.card I := by
  classical
  let K := (Primitive.setwise ⊤ (s : Set I)).comap p
  let f (q : G ⧸ K) := regions I (p q.out) s
  rw [Subgroup.index_eq_card,← Fintype.card_finset,← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective f
  intro a b he
  have hm : a.out⁻¹ * b.out ∈ K := by
    have hs : Stable (p (a.out⁻¹ * b.out)) s := by
      apply move_eq.mp
      change regions I (p a.out) s = regions I (p b.out) s at he
      rw [map_mul,map_inv,map_mul,map_inv,Perm.mul_apply,← he,Perm.inv_def,symm_apply_apply]
    exact ⟨Subgroup.mem_top _,fun x => (hs x).symm⟩
  exact (Quotient.out_eq a).symm.trans ((QuotientGroup.eq.mpr hm).trans (Quotient.out_eq b))

namespace Tree.Crown

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

noncomputable def side (v : R.members u) (s : Finset (T.children u.val)) :=
  Tree.join (s.map (R.labels u v).toEmbedding)

theorem mem_side {v : R.members u} {s : Finset (T.children u.val)} {x : X} :
    x ∈ R.side u v s ↔ ∃ i ∈ s, x ∈ (R.labels u v i).val := by
  rw [side,Tree.join,Finset.mem_biUnion]
  constructor
  · rintro ⟨c,hc,hx⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hc
    exact ⟨i,hi,hx⟩
  rintro ⟨i,hi,hx⟩
  exact ⟨_,Finset.mem_map.mpr ⟨_,hi,rfl⟩,hx⟩

theorem side_le (v : R.members u) (s : Finset (T.children u.val)) : R.side u v s ⊆ v.val := by
  intro x hx
  obtain ⟨i,_,hi⟩ := (R.mem_side u).mp hx
  exact R.tile_subset u v i hi

theorem side_card (v : R.members u) (s : Finset (T.children u.val)) :
    (R.side u v s).card = s.card * T.width v.val := by
  have hd : (↑(s.map (R.labels u v).toEmbedding) : Set (T.children v.val)).PairwiseDisjoint
      Subtype.val :=
    fun i _ j _ h => T.disjoint i.property j.property (fun e => h (Subtype.ext e))
  rw [side,Tree.join,Finset.card_biUnion hd]
  calc
    _ = ∑ _ ∈ s.map (R.labels u v).toEmbedding, T.width v.val :=
      Finset.sum_congr rfl (fun i _ => R.child_size (R.asTop u v) i.property)
    _ = _ := by rw [Finset.sum_const,Finset.card_map,smul_eq_mul]

theorem side_cover (v : R.members u) (s : Finset (T.children u.val)) :
    R.side u v s ∪ R.side u v sᶜ = v.val := by
  refine Finset.Subset.antisymm (Finset.union_subset (R.side_le u v s) (R.side_le u v sᶜ)) ?_
  intro x hx
  obtain ⟨c,hc,he⟩ := T.cover hx (T.active_large (T.mem_tops.mp (R.member_top u v.property)).1)
  obtain ⟨i,hi⟩ := (R.labels u v).surjective ⟨c,hc⟩
  have ht : x ∈ (R.labels u v i).val := by rw [hi]; exact he
  by_cases h : i ∈ s
  · exact Finset.mem_union_left _ ((R.mem_side u).mpr ⟨i,h,ht⟩)
  exact Finset.mem_union_right _ ((R.mem_side u).mpr ⟨i,Finset.mem_compl.mpr h,ht⟩)

theorem side_apart (v : R.members u) (s : Finset (T.children u.val)) :
    Disjoint (R.side u v s) (R.side u v sᶜ) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hx⟩ := (R.mem_side u).mp hx
  obtain ⟨j,hj,hy⟩ := (R.mem_side u).mp hy
  have hn : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
  exact Finset.disjoint_left.mp (R.tile_disjoint u i j hn)
    ((R.mem_tile u).mpr ⟨v,hx⟩) ((R.mem_tile u).mpr ⟨v,hy⟩)

theorem side_patch (v : R.members u) {s : Finset (T.children u.val)}
    (hs : 2 ≤ s.card) (hl : 3 * s.card ≤ 2 * (T.children u.val).card) :
    T.Patch v.val (R.side u v s) := by
  apply join_patch (T.top_node (R.member_top u v.property)) (by rwa [Finset.card_map])
  intro he
  have hc := congrArg Finset.card he
  rw [Finset.card_map,Finset.card_univ,Fintype.card_coe,R.count] at hc
  omega

theorem side_fixed (v : R.members u) {s : Finset (T.children u.val)}
    (g : H) (hs : Stable (R.project u g).val s) : Stable g.val (R.side u v s) := by
  apply move_eq.mp
  apply move_eq_of_mem
  intro x hx
  obtain ⟨i,hi,hx⟩ := (R.mem_side u).mp hx
  refine (R.mem_side u).mpr ⟨_,(hs i).mpr hi,?_⟩
  rw [← R.aligned u v g i,move_mem]
  exact hx

end Tree.Crown
end GI.Auxiliary.SingleExponential.Forest
