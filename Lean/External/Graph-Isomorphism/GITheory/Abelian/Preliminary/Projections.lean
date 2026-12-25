module

public import GITheory.Abelian.Preliminary.Direct.Expansion

@[expose] public section

/-!
# Projections used by both preliminary reductions

The common kernel of the top and action map and the residual quotient
is the product of the centers. All statements refer to the denoted
ambient group and allow arbitrary charts over it.
-/

namespace GI.Abelian.Preliminary

open Subgroup

variable {G Q I : Type*} [Group G] [Group Q] {K : I → Type} [∀ i, Group (K i)]
    (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (E : ∀ i, Subgroup (K i))
    [(product π e E).Normal]

abbrev joint := π.prod (QuotientGroup.mk' (centralizer (product π e E : Set G)))

abbrev residualMap := QuotientGroup.mk' (product π e E)

theorem joint_ker : (joint π e E).ker =
    π.ker ⊓ centralizer (product π e E : Set G) := by
  ext x
  rw [MonoidHom.mem_ker,mem_inf,MonoidHom.mem_ker]
  exact Prod.ext_iff.trans (and_congr Iff.rfl (QuotientGroup.eq_one_iff x))

theorem both_ker : (joint π e E).ker ⊓ (residualMap π e E).ker =
    product π e (Direct.centers E) := by
  rw [joint_ker,residualMap,QuotientGroup.ker_mk',← center_product,
    inf_comm,← inf_assoc,inf_eq_left.mpr (product_le π e E)]

theorem joint_iff (x : π.ker) : joint π e E x.val = 1 ↔
    ∀ i, e x i ∈ centralizer (E i : Set (K i)) := by
  rw [← MonoidHom.mem_ker,joint_ker,mem_inf,coordinate_central]
  exact and_iff_right x.property

omit [(product π e E).Normal] in
theorem quotient_agree {P : Type*} [Group P] (f : G →* P) (x y : G) :
    f x = f y ↔ x*y⁻¹ ∈ f.ker := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]

theorem joint_residual (x y : G) :
    joint π e E x = joint π e E y ∧ residualMap π e E x = residualMap π e E y ↔
      x*y⁻¹ ∈ product π e (Direct.centers E) := by
  rw [quotient_agree,quotient_agree (residualMap π e E),← mem_inf,both_ker]

theorem saturated_iff (A : Subgroup G) (g : G) :
    g ∈ Direct.saturated π e A E ↔ residualMap π e E g ∈ A.map (residualMap π e E) := by
  constructor
  · rintro ⟨x,hx,hm⟩
    have h : residualMap π e E x.val = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((product_iff π e E x).mpr hm)
    exact ⟨_,hx,by rw [map_mul,map_inv,h,inv_one,one_mul]⟩
  rintro ⟨a,ha,he⟩
  have hg := (quotient_agree _ _ _).mp he.symm
  rw [residualMap,QuotientGroup.ker_mk'] at hg
  obtain ⟨x,hx,hm⟩ := (product_mem π e E).mp hg
  exact ⟨x,by rwa [hx,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one],hm⟩

end GI.Abelian.Preliminary
