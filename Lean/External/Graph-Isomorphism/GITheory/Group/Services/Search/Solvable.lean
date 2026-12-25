module

public import GITheory.Group.Services.Search.Elevate

@[expose] public section

/-!
# Solvable subnormal atoms

A solvable subnormal subgroup is contained in a solvable normal
subgroup. At each step up the subnormal chain take the normal closure
inside the next ambient subgroup. Its solvability follows from the
characteristic solvable radical of the current normal subgroup.
-/

namespace GI.Service

open Subgroup

variable {G : Type*} [Group G] [Finite G] {A : Subgroup G}

theorem subnormal_solvable_le (hs : A.IsSubnormal) (K : Subgroup G)
    (hk : K ≤ A) (hn : (K.subgroupOf A).Normal) [Group.IsSolvable K] :
    ∃ L : Subgroup G, L.Normal ∧ Group.IsSolvable L ∧ K ≤ L := by
  induction hs generalizing K with
  | top =>
    have h := (normal_subgroupOf_iff_le_normalizer hk).mp hn
    exact ⟨K,normalizer_eq_top_iff.mp (top_unique h),inferInstance,le_rfl⟩
  | step A B hab _ ha ih =>
    let D := A.subgroupOf B
    let J := (K.subgroupOf B).subgroupOf D
    have : J.Normal := by
      constructor
      intro y hy z
      exact hn.conj_mem ⟨y.val.val,y.property⟩ hy ⟨z.val.val,z.property⟩
    have : Group.IsSolvable J := by
      let i : J →* K := MonoidHom.codRestrict
        ((B.subtype.comp D.subtype).comp J.subtype) K (fun y => y.property)
      exact Group.isSolvable_of_isSolvable_injective (f := i)
        (fun _ _ he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg K.subtype he))))
    let M := hull J
    have : Group.IsSolvable M := solvable_hull
    have : Group.IsSolvable (M.map B.subtype) :=
      Group.isSolvable_of_surjective (B.subtype.subgroupMap_surjective M)
    have hm : ((M.map B.subtype).subgroupOf B).Normal := by
      rw [subgroupOf,comap_map_eq_self_of_injective B.subtype_injective]
      infer_instance
    obtain ⟨L,hl,hs,he⟩ := ih _ (map_subtype_le M) hm
    refine ⟨L,hl,hs,le_trans ?_ he⟩
    intro y hy
    let b : B := ⟨y,hab (hk hy)⟩
    have hb : (⟨b,hk hy⟩ : D) ∈ J := hy
    exact ⟨b,into_hull J hb,rfl⟩

theorem subnormal_solvable (hs : A.IsSubnormal) [Group.IsSolvable A] :
    ∃ L : Subgroup G, L.Normal ∧ Group.IsSolvable L ∧ A ≤ L :=
  subnormal_solvable_le hs A le_rfl (by rw [subgroupOf_self]; infer_instance)

end GI.Service
