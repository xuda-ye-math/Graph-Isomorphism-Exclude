module

public import GITheory.Abelian.Preliminary.Moves
public import GITheory.Abelian.Preliminary.Projections
public import GITheory.Group.Maps

@[expose] public section

/-!
# The aligned pair cover

An aligned pair agrees after quotienting by the named central subgroup.
Inside this cover the equality test contains the diagonal of every normal
subgroup centralized by the discrepancy. We can divide by that diagonal
before calling the ordinary solver.
-/

namespace GI.Abelian.Preliminary.Centers

open Subgroup

variable {H G : Type*} [Group H] [Group G]

def z (E : Subgroup G) : Subgroup G := (center E).map E.subtype

theorem z_le (E : Subgroup G) : z E ≤ E :=
  map_subtype_le _

theorem z_central (E : Subgroup G) : z E ≤ centralizer (E : Set G) := by
  rintro a ⟨u,hu,rfl⟩
  exact mem_centralizer_iff.mpr fun v hv =>
    congrArg Subtype.val (mem_center_iff.mp hu ⟨v,hv⟩)

theorem z_eq (E : Subgroup G) : z E = E ⊓ centralizer (E : Set G) := by
  refine le_antisymm (le_inf (z_le E) (z_central E)) ?_
  exact fun a ha => ⟨⟨a,ha.1⟩,mem_center_iff.mpr fun b =>
    Subtype.ext (mem_centralizer_iff.mp ha.2 b b.property),rfl⟩

instance z_normal (E : Subgroup G) [E.Normal] : (z E).Normal := by
  rw [z_eq]
  infer_instance

variable (q : H →* G) (Z : Subgroup G) [Z.Normal]

def pairs : Subgroup (H × H) :=
  equalPairs ((QuotientGroup.mk' Z).comp q) ((QuotientGroup.mk' Z).comp q)

theorem mem_pairs (x : H × H) : x ∈ pairs q Z ↔ q x.1 * (q x.2)⁻¹ ∈ Z := by
  rw [pairs,mem_equalPairs,MonoidHom.comp_apply,MonoidHom.comp_apply,
     quotient_agree,QuotientGroup.ker_mk']

def image : pairs q Z →* pairs (MonoidHom.id G) Z where
  toFun x := ⟨(q x.val.1,q x.val.2),(mem_pairs _ _ _).mpr ((mem_pairs _ _ _).mp x.property)⟩
  map_one' := Subtype.ext (Prod.ext (map_one q) (map_one q))
  map_mul' _ _ := Subtype.ext (Prod.ext (map_mul q _ _) (map_mul q _ _))

theorem image_onto (hq : Function.Surjective q) : Function.Surjective (image q Z) := by
  rintro ⟨⟨a,b⟩,h⟩
  obtain ⟨x,rfl⟩ := hq a
  obtain ⟨y,rfl⟩ := hq b
  exact ⟨⟨(x,y),(mem_pairs _ _ _).mpr ((mem_pairs _ _ _).mp h)⟩,rfl⟩

def diag (E : Subgroup G) : Subgroup (pairs q Z) :=
  ((equalPairs q q) ⊓ (E.comap q).prod ⊤).comap (pairs q Z).subtype

theorem mem_diag (E : Subgroup G) (x : pairs q Z) :
    x ∈ diag q Z E ↔ q x.val.1 = q x.val.2 ∧ q x.val.1 ∈ E :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,mem_top _⟩⟩

theorem diag_comap (E : Subgroup G) :
    (diag (MonoidHom.id G) Z E).comap (image q Z) = diag q Z E := by
  ext x
  rw [mem_comap,mem_diag,mem_diag]
  rfl

end GI.Abelian.Preliminary.Centers
