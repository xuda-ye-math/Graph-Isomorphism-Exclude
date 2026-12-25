module

public import GITheory.Auxiliary.SingleExponential.Forest.Support

@[expose] public section

/-!
# Testing the half stabilizer on the original letters

The union of a set of siblings remembers the exact subset of children.
Stabilizing the selected half therefore needs just one setwise test in
the original action. Transitivity makes the resulting subgroup proper.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)
  (s : Finset (T.children u.val))

theorem subset_join (i : T.children u.val) : i.val ⊆ Tree.join s ↔ i ∈ s := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := T.inhabited _ (T.child.mp i.property).1
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp (h ha)
    by_contra hn
    exact Finset.disjoint_left.mp (T.disjoint i.property j.property
      (fun e => hn (Subtype.ext e ▸ hj))) ha he
  exact fun hi _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩

theorem stable_join (g : H) :
    Stable (R.project u g).val s ↔ regions X g.val (Tree.join s) = Tree.join s := by
  constructor
  · intro h
    apply move_eq_of_mem
    intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,(h i).mpr hi,show g.val x ∈ ((R.project u g).val i).val from
      move_mem.mpr he⟩
  intro h i
  rw [← subset_join,← subset_join,R.project_apply]
  exact (congrArg (regions X g.val i.val ⊆ ·) h.symm).to_iff.trans (move_subset _)

theorem halve_iff (g : H) :
    g.val ∈ R.halve u s ↔ regions X g.val (Tree.join s) = Tree.join s := by
  rw [← R.stable_join]
  change H.subtype g ∈ Subgroup.map H.subtype _ ↔ _
  rw [Subgroup.mem_map_iff_mem H.subtype_injective]
  exact ⟨fun h i => (h.2 i).symm,fun h => ⟨Subgroup.mem_top _,fun i => (h i).symm⟩⟩

theorem proper (hs : s.card = (T.children u.val).card / 2) : R.halve u s < H := by
  have := (R.large u).1
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < sᶜ.card by
    rw [Finset.card_compl,Fintype.card_coe]; omega)
  have := R.many u
  obtain ⟨p,hp⟩ := alternating_transitive (show 4 ≤ Nat.card (T.children u.val) by omega) i j
  obtain ⟨g,rfl⟩ := R.project_onto u p
  refine lt_of_le_of_ne (Subgroup.map_subtype_le _) (fun e => ?_)
  have ht := (R.stable_join u s g).mpr ((R.halve_iff u s g).mp (e.symm ▸ g.property))
  exact Finset.mem_compl.mp hj (hp ▸ (ht i).mpr hi)

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
