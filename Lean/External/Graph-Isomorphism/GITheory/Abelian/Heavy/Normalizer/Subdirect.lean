module

public import GITheory.Abelian.Heavy.Normalizer.Intersection

@[expose] public section

/-!
# Outer actions inside a block kernel

Let P be normal and faithfully represented by a family of homomorphisms.
For another normal subgroup N, use the image of N intersect P in each
coordinate. The common kernel of the outer actions maps to a solvable
subgroup modulo N and its centralizer, even if N moves the blocks.
-/

namespace GI.Abelian.Heavy.Normalizer

open Subgroup

variable {G : Type*} [Group G]

abbrev envelope (N : Subgroup G) : Subgroup G := N ⊔ centralizer (N : Set G)

section Coordinates

variable {P N : Subgroup G} [P.Normal] [N.Normal]
    {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, Group (H i)]
    (f : ∀ i, P →* H i)

omit [P.Normal] [Fintype ι] in
theorem common_centralizer
    (hsep : ∀ x, (∀ i, f i x = 1) → x = 1) (N : Subgroup G) :
    (⨅ i, (centralizer (((N.subgroupOf P).map (f i)) : Set (H i))).comap (f i)).map
        P.subtype ≤ centralizer ((P ⊓ N : Subgroup G) : Set G) := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff.mpr
  intro y hy
  let z : P := ⟨y,hy.1⟩
  have he : z*x = x*z := by
    apply inv_mul_eq_one.mp
    apply hsep
    intro i
    rw [map_mul,map_inv,map_mul,map_mul,inv_mul_eq_one]
    exact mem_centralizer_iff.mp (mem_iInf.mp hx i : f i x ∈
      centralizer (((N.subgroupOf P).map (f i)) : Set (H i))) _ (mem_map_of_mem _ hy.2)
  exact congrArg Subtype.val he

theorem solvable_kernel (hsep : ∀ x, (∀ i, f i x = 1) → x = 1)
    (hD : ∀ i, ((N.subgroupOf P).map (f i)).Normal)
    (U : Subgroup P) (hu : ∀ x ∈ U, ∀ i, f i x ∈ envelope ((N.subgroupOf P).map (f i))) :
    Group.IsSolvable (((QuotientGroup.mk' (envelope N)).comp P.subtype).comp U.subtype).range := by
  let q := (QuotientGroup.mk' (envelope N)).comp P.subtype
  let D := fun i => (N.subgroupOf P).map (f i)
  let L := fun i => (centralizer ((D i) : Set (H i))).comap (f i)
  have : ∀ i, (L i).Normal := fun i => by
    have : (D i).Normal := hD i
    exact (show (centralizer (D i : Set (H i))).Normal from inferInstance).comap _
  have hc := common_centralizer f hsep N
  have ht : ⁅⨅ i, L i, ⨅ i, L i⁆ ≤ q.ker := by
    have he := centralizes_derived (map_subtype_le _) hc
    rw [← map_commutator] at he
    intro x hx
    exact (QuotientGroup.eq_one_iff x.val).mpr
      (mem_sup_right (he (mem_map_of_mem P.subtype hx)))
  rw [MonoidHom.range_comp,subtype_range]
  apply solvable_intersection q U L _ ht
  rintro i _ ⟨x,hx,rfl⟩
  have : (D i).Normal := hD i
  obtain ⟨a,ha,b,hb,he⟩ := mem_sup_of_normal_left.mp
    (show f i x ∈ D i ⊔ centralizer ((D i) : Set (H i)) from hu x hx i)
  obtain ⟨z,hz,rfl⟩ := ha
  have hq : q z = 1 := (QuotientGroup.eq_one_iff z.val).mpr (mem_sup_left hz)
  refine ⟨z⁻¹*x,?_,by rw [map_mul,map_inv,hq,inv_one,one_mul]⟩
  change f i (z⁻¹*x) ∈ centralizer ((D i) : Set (H i))
  rwa [map_mul,map_inv,← he,inv_mul_cancel_left]

end Coordinates

end GI.Abelian.Heavy.Normalizer
