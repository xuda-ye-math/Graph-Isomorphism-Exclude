module

public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# The abelian factor product under a subgroup descent

Suppose J is normal in H, and a subgroup L supplements J and contains
a normal subgroup C of J with the same abelian factor product as J.
In every quotient of H, passing to the image of L preserves or increases
the product of the abelian composition factor orders. Thus one descent
works for all denominators simultaneously.
-/

namespace GI.Position.Batches.Selection

open GI.abelianOrder

variable {H G : Type*} [Group H] [Group G] [Finite H] [Finite G]

theorem swap_intersection (J L : Subgroup H) :
    abelianOrder (J.subgroupOf L) = abelianOrder (L.subgroupOf J) := by
  rw [congr ((J.subgroupOf L).equivMapOfInjective _ L.subtype_injective),
    congr ((L.subgroupOf J).equivMapOfInjective _ J.subtype_injective),
    Subgroup.subgroupOf_map_subtype,Subgroup.subgroupOf_map_subtype,inf_comm]

theorem normal_inclusion {C D : Subgroup H} [C.Normal] (h : C ≤ D) :
    abelianOrder C ≤ abelianOrder D := by
  rw [← congr (Subgroup.subgroupOfEquivOfLe h)]
  exact normal _

theorem preserve_image (f : H →* G) (hf : Function.Surjective f)
    (C : Subgroup H) [C.Normal] (hc : abelianOrder H ≤ abelianOrder C) :
    abelianOrder G ≤ abelianOrder (C.map f) := by
  apply Nat.le_of_mul_le_mul_left _ (pos f.ker)
  refine (surjection f hf).symm.le.trans (hc.trans ?_)
  rw [surjection _ (f.subgroupMap_surjective C),Subgroup.ker_subgroupMap,swap_intersection]
  exact Nat.mul_le_mul_right _ (normal _)

theorem supplement_bound (J L : Subgroup H) [J.Normal] (hl : L ⊔ J = ⊤)
    (h : abelianOrder J ≤ abelianOrder (L.subgroupOf J)) :
    abelianOrder H ≤ abelianOrder L := by
  let p := (QuotientGroup.mk' J).comp L.subtype
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show x ∈ L ⊔ J from hl.symm ▸ Subgroup.mem_top x)
    exact ⟨⟨a,ha⟩,(QuotientGroup.mk_mul_of_mem a hb).symm⟩
  have hk : p.ker = J.subgroupOf L := by
    ext x
    exact QuotientGroup.eq_one_iff x.val
  rw [quotient J,surjection p hp,hk,swap_intersection]
  exact Nat.mul_le_mul_right _ h

theorem quotient_bound (q : H →* G) (hq : Function.Surjective q) (J L : Subgroup H)
    [J.Normal] (hl : L ⊔ J = ⊤) (C : Subgroup J) [C.Normal]
    (hc : abelianOrder J ≤ abelianOrder C) (hcl : C ≤ L.subgroupOf J) :
    abelianOrder G ≤ abelianOrder (L.map q) := by
  have := Subgroup.Normal.map (H := J) inferInstance q hq
  apply supplement_bound (J.map q) (L.map q)
  · rw [← Subgroup.map_sup,hl,Subgroup.map_top_of_surjective _ hq]
  have := Subgroup.Normal.map (H := C) inferInstance _ (q.subgroupMap_surjective J)
  refine (preserve_image _ (q.subgroupMap_surjective J) C hc).trans
    (normal_inclusion ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.val,hcl hx,rfl⟩

theorem invariant (q : H →* G) (J L : Subgroup H) [J.Normal] (hl : L ⊔ J = ⊤)
    (C : Subgroup J) [C.Normal] (hc : abelianOrder J ≤ abelianOrder C)
    (hcl : C ≤ L.subgroupOf J) : abelianOrder q.range ≤ abelianOrder (L.map q) := by
  have h := quotient_bound _ q.rangeRestrict_surjective J L hl C hc hcl
  rw [congr ((L.map q.rangeRestrict).equivMapOfInjective _ q.range.subtype_injective),
    Subgroup.map_map,q.subtype_comp_rangeRestrict] at h
  exact h

end GI.Position.Batches.Selection
