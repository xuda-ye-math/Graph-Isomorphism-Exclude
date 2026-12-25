module

public import GITheory.Group.Abelian.PrimitiveOrder
public import GITheory.Group.Splitting.Blocks

@[expose] public section

/-!
# The product of abelian factor orders of a permutation group

The elementary solvable bound passes through arbitrary invariant
partitions. The existence of a solvable subgroup with order at least
the abelian product then proves the same estimate for every subgroup
of the symmetric group.
-/

namespace GI.abelianOrder

open Equiv GI.Primitive GI.RightAction

theorem solvable_permutation {X : Type*} [Finite X] (H : Subgroup (Perm X)) [Group.IsSolvable H] :
    Nat.card H ≤ 4^(Nat.card X - 1) := by
  classical
  rcases subsingleton_or_nontrivial H with hs | hn
  · rw [Nat.card_unique]
    exact Nat.one_le_pow _ _ (by decide)
  have hf : Function.Injective (action H).toPerm := by
    rw [toPerm_ofPerm]
    exact H.subtype_injective
  rcases (action H).primitive_or_partition (MonoidHom.id H) Function.surjective_id
      (by rw [MonoidHom.ker_eq_bot _ hf]; exact bot_le) with hp | ⟨r,hr,hb,ht⟩
  · exact hp.solvable_order hf
  have : Nonempty X := by
    by_contra! he
    exact hb (Setoid.ext (fun x _ => isEmptyElim x))
  let _ := Fintype.ofFinite (Quotient r)
  apply Splitting.order_blocks hr hf
  · have := blocks_smaller hb
    let f := ((action H).onBlocks r hr).toPerm
    have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
    exact solvable_permutation f.range
  · intro i
    have := block_smaller ht i
    let f := (hr.onKernel i).toPerm
    have : Group.IsSolvable f.range := Group.isSolvable_of_surjective f.rangeRestrict_surjective
    exact solvable_permutation f.range
termination_by Nat.card X

theorem permutation {X : Type*} [Finite X] (H : Subgroup (Perm X)) :
    abelianOrder H ≤ 4^(Nat.card X - 1) := by
  obtain ⟨K,hk,horder⟩ := exists_solvable H
  have : Group.IsSolvable (K.map H.subtype) :=
    Group.isSolvable_of_surjective (H.subtype.subgroupMap_surjective K)
  have ht := solvable_permutation (K.map H.subtype)
  rw [Subgroup.card_map_of_injective H.subtype_injective] at ht
  exact horder.trans ht

theorem faithful {G X : Type*} [Group G] [Finite G] [Finite X] (f : G →* Perm X)
    (hf : Function.Injective f) : abelianOrder G ≤ 4^(Nat.card X - 1) :=
  (of_injective f hf).le.trans (permutation _)

end GI.abelianOrder
