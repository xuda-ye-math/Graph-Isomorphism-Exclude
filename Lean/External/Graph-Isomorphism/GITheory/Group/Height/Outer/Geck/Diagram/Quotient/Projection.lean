module

public import GITheory.Group.Height.Outer.Catalog

@[expose] public section

/-!
# Restricting a central quotient to a centerless subgroup

A surjection to a perfect group remains surjective on every subgroup
containing the derived subgroup. A central kernel intersects every
centerless subgroup trivially. The same assertion holds after
realizing the domain as an injective image.
-/

namespace GI.Geck.Bruhat

open Subgroup

variable {G A T : Type*} [Group G] [Group A] [Group T]

theorem central_restriction {R J : Subgroup G} (hr : R ≤ J) (hd : ⁅J,J⁆ ≤ R)
    (hz : center R = ⊥) [Group.IsPerfect T] (q : J →* T)
    (hq : Function.Surjective q) (hk : q.ker ≤ center J) :
    Function.Bijective (q.comp (inclusion hr)) := by
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    have h : inclusion hr x ∈ center J := hk hx
    rw [← hz]
    apply mem_center_iff.mpr
    intro y
    apply inclusion_injective hr
    rw [map_mul,map_mul]
    exact mem_center_iff.mp h _
  intro t
  have he : (_root_.commutator J).map q = ⊤ := by
    rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hq,← commutator_def,
      Group.IsPerfect.commutator_eq_top]
  obtain ⟨x,hx,ht⟩ := mem_map.mp (show t ∈ (_root_.commutator J).map q by rw [he]; exact mem_top _)
  have hm := mem_map_of_mem J.subtype hx
  rw [map_subtype_commutator] at hm
  exact ⟨⟨x.val,hd hm⟩,ht⟩

theorem central_precomp (q : A →* T) (hk : q.ker ≤ center A)
    (f : G →* A) (hf : Function.Injective f) : (q.comp f).ker ≤ center G := by
  intro x hx
  apply mem_center_iff.mpr
  intro y
  apply hf
  rw [map_mul,map_mul]
  exact mem_center_iff.mp (hk (show f x ∈ q.ker from hx)) _

theorem intermediate_image (f : A →* G) (F : Subgroup G) (he : f.range = F)
    (J : Subgroup A) (hJ : _root_.commutator A ≤ J) :
    ⁅F,F⁆ ≤ J.map f ∧ J.map f ≤ F := by
  rw [← he,← map_commutator_eq]
  exact ⟨map_mono hJ,J.map_le_range f⟩

end GI.Geck.Bruhat
