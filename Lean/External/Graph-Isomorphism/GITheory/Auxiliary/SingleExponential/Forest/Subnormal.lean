module

public import GITheory.Auxiliary.SingleExponential.Forest.Series
public import GITheory.Auxiliary.SingleExponential.Forest.Local
public import GITheory.Position.Lift

@[expose] public section

/-!
# Subnormal images at reduced vertices

Use a stabilizer inside the current group as the source of the local
action. A subnormal subgroup of the current group either fills this
simple image or acts trivially there. Applying the test successively to
subnormal kernels gives a series criterion for the whole group.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

theorem Series.of_subnormal_images {G : Type} [Group G] [Finite G]
    (h : ∀ N : Subgroup G, N.IsSubnormal → N ≠ ⊥ →
      ∃ (S : Type) (_ : Group S) (_ : Finite S) (_ : Nontrivial S) (p : N →* S),
        Function.Surjective p ∧ Series S) : Series G := by
  suffices ∀ N : Subgroup G, N.IsSubnormal → Series N from
    (this ⊤ .top).transport Subgroup.topEquiv
  intro N hn
  induction N using WellFoundedLT.induction with
  | ind N ih =>
    rcases N.bot_or_nontrivial with rfl|hN
    · exact trivial _
    obtain ⟨S,_,_,hs,p,hp,hq⟩ := h N hn (N.nontrivial_iff_ne_bot.mp hN)
    have hlt : p.ker.map N.subtype < N := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le _) fun he => ?_
      have he' : p.ker = ⊤ := Subgroup.map_injective N.subtype_injective (by
        rw [he,Subgroup.map_top,Subgroup.subtype_range])
      obtain ⟨s,hne⟩ := exists_ne (1 : S)
      obtain ⟨x,rfl⟩ := hp s
      exact hne (MonoidHom.mem_ker.mp (he'.symm ▸ Subgroup.mem_top x))
    have hk := ih _ hlt (p.normal_ker.isSubnormal.trans' hn)
    exact extension p hp (hk.transport (p.ker.equivMapOfInjective N.subtype
      N.subtype_injective).symm) hq

namespace Tree

variable {X : Type} [Fintype X] [DecidableEq X] (T : Tree X)
  {H : Subgroup (Perm X)} {u : Finset X}

def stab (H : Subgroup (Perm X)) (u : Finset X) :=
  (scope u (T.children u)).subgroupOf H

def atVertex (H : Subgroup (Perm X)) (u : Finset X) : T.stab H u →* T.image H u :=
  let inc : T.stab H u →* scope u (T.children u) :=
    (H.subtype.comp (T.stab H u).subtype).codRestrict _ fun g => g.property
  ((observe _ _).comp inc).codRestrict _ fun g => ⟨inc g,g.val.property,rfl⟩

theorem atVertex_onto (H : Subgroup (Perm X)) (u : Finset X) :
    Function.Surjective (T.atVertex H u) := by
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨⟨g.val,hg⟩,g.property⟩,rfl⟩

theorem atVertex_apply (g : T.stab H u) (v : T.children u) :
    ((T.atVertex H u g).val v).val = regions X g.val.val v.val := rfl

theorem stab_iff (ha : H ≤ T.aut) {g : H} : g ∈ T.stab H u ↔ Stable g.val u :=
  ⟨fun h => (mem_scope.mp h).1,fun h => T.in_scope (ha g.property) h⟩

theorem restricted_image (H : Subgroup (Perm X)) (M : Subgroup H) (u : Finset X) :
    (M.subgroupOf (T.stab H u)).map (T.atVertex H u) =
      (T.image (M.map H.subtype) u).subgroupOf (T.image H u) := by
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k.val.val,k.property⟩,⟨k.val,hk,rfl⟩,rfl⟩
  rintro ⟨⟨x,hx⟩,⟨k,hk,he⟩,hg⟩
  change k.val = x at he
  subst x
  exact ⟨⟨k,hx⟩,hk,Subtype.ext hg⟩

variable {T}

def LargeAt (T : Tree X) (H : Subgroup (Perm X)) (u : Finset X) : Prop :=
  1024 ≤ (T.children u).card ∧ T.image H u = alternatingGroup (T.children u)

theorem Reduced.large (hr : T.Reduced H) (hu : u ∈ T.active H) : T.LargeAt H u := hr u hu

theorem LargeAt.simple (hr : T.LargeAt H u) :
    IsSimpleGroup (T.image H u) := by
  obtain ⟨hs,he⟩ := hr
  rw [he]
  exact alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; omega)

theorem LargeAt.series (hr : T.LargeAt H u) :
    Series (T.image H u) := by
  obtain ⟨hs,he⟩ := hr
  rw [he]
  exact Series.alternating (by rwa [Nat.card_eq_fintype_card,Fintype.card_coe])

theorem LargeAt.image_eq (hr : T.LargeAt H u) {M : Subgroup H} (hm : M.IsSubnormal)
    (hu : u ∈ T.active (M.map H.subtype)) : T.image (M.map H.subtype) u = T.image H u := by
  have hne := (T.mem_active.mp hu).2
  have hi := hr.simple
  have hs := (hm.subgroupOf (K := T.stab H u)).map (T.atVertex_onto H u)
  rw [T.restricted_image] at hs
  rcases hs.eq_bot_or_top_of_isSimpleGroup hi with he|he
  · exact False.elim (hne (by
      rw [← Subgroup.map_subgroupOf_eq_of_le (show T.image (M.map H.subtype) u ≤ T.image H u
        from look_mono (Subgroup.map_subtype_le _)),he,Subgroup.map_bot]))
  exact le_antisymm (look_mono (Subgroup.map_subtype_le _)) (Subgroup.subgroupOf_eq_top.mp he)

variable {M : Subgroup H}

def view (h : M ≤ T.stab H u) : M →* T.image H u :=
  (T.atVertex H u).comp (Subgroup.inclusion h)

theorem view_onto (hr : T.LargeAt H u) (hm : M.IsSubnormal)
    (hu : u ∈ T.active (M.map H.subtype)) (h : M ≤ T.stab H u) :
    Function.Surjective (view h) := by
  have ht := T.restricted_image H M u
  rw [hr.image_eq hm hu,Subgroup.subgroupOf_self] at ht
  intro y
  obtain ⟨g,hg,rfl⟩ := (show y ∈ (M.subgroupOf (T.stab H u)).map (T.atVertex H u)
    from ht.symm ▸ Subgroup.mem_top y)
  exact ⟨⟨g.val,hg⟩,rfl⟩

end Tree
end GI.Auxiliary.SingleExponential.Forest
