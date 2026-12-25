module

public import GIReduce.Abelian.Preliminary.Quartic.Centers.Diagonal

@[expose] public section

/-!
# The local extension after dividing by the heavy diagonal

The residual group maps onto the old quotient. Its kernel is exactly
one copy of the center, embedded by a discrepancy in the first factor.
-/

namespace GI.Abelian.Preliminary.Centers

open Subgroup

variable {G : Type} [Group G] (E : Subgroup G) [E.Normal]

abbrev source := pairs (MonoidHom.id G) (z E)
abbrev common := diag (MonoidHom.id G) (z E) E
abbrev target := source E ⧸ common E

def samePair (x : G) : source E :=
  ⟨(x,x),(mem_pairs _ _ _).mpr (by change x * x⁻¹ ∈ z E; rw [mul_inv_cancel]; exact one_mem _)⟩

def scalar : center E →* source E where
  toFun x := ⟨(x.val.val,1),(mem_pairs _ _ _).mpr (by
    change x.val.val * 1⁻¹ ∈ z E
    rw [inv_one,mul_one]
    exact ⟨x.val,x.property,rfl⟩)⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul _).symm)

def first : source E →* G := (MonoidHom.fst G G).comp (source E).subtype

def residual : target E →* G ⧸ E :=
  QuotientGroup.lift (common E) ((QuotientGroup.mk' E).comp (first E)) (by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr ((mem_diag _ _ _ _).mp hx).2)

theorem residual_mk (x : source E) :
    residual E (QuotientGroup.mk' (common E) x) = QuotientGroup.mk' E x.val.1 := rfl

theorem residual_onto : Function.Surjective (residual E) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective E x
  exact ⟨QuotientGroup.mk' (common E) (samePair E a),rfl⟩

def kernelMap : center E →* (residual E).ker :=
  ((QuotientGroup.mk' (common E)).comp (scalar E)).codRestrict (residual E).ker
    fun x => (QuotientGroup.eq_one_iff _).mpr x.val.property

theorem kernelMap_inj : Function.Injective (kernelMap E) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro x hx
  have h : scalar E x ∈ common E := (QuotientGroup.eq_one_iff _).mp
    (congrArg Subtype.val hx)
  exact Subtype.ext (Subtype.ext ((mem_diag _ _ _ _).mp h).1)

theorem kernelMap_onto : Function.Surjective (kernelMap E) := by
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (common E) x
  have ha : a.val.1 ∈ E := (QuotientGroup.eq_one_iff _).mp hx
  have hd : a.val.1 * a.val.2⁻¹ ∈ z E := (mem_pairs _ _ _).mp a.property
  have hb : a.val.2 ∈ E := by
    have h := E.mul_mem (E.inv_mem (z_le E hd)) ha
    rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at h
  obtain ⟨w,hw,he⟩ := hd
  change w.val = a.val.1 * a.val.2⁻¹ at he
  let v : center E := ⟨w,hw⟩
  have hh : a = scalar E v * samePair E a.val.2 := by
    apply Subtype.ext
    apply Prod.ext
    · change a.val.1 = w.val * a.val.2
      rw [he,inv_mul_cancel_right]
    exact (one_mul _).symm
  have hm : QuotientGroup.mk' (common E) (samePair E a.val.2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ((mem_diag _ _ _ _).mpr ⟨rfl,hb⟩)
  refine ⟨v,Subtype.ext ?_⟩
  change QuotientGroup.mk' (common E) (scalar E v) = QuotientGroup.mk' (common E) a
  conv_rhs => rw [hh,map_mul,hm,mul_one]

noncomputable def kernelEquiv : center E ≃* (residual E).ker :=
  MulEquiv.ofBijective (kernelMap E) ⟨kernelMap_inj E,kernelMap_onto E⟩

noncomputable def factorEquiv : target E ⧸ (residual E).ker ≃* G ⧸ E :=
  QuotientGroup.quotientKerEquivOfSurjective _ (residual_onto E)

end GI.Abelian.Preliminary.Centers
