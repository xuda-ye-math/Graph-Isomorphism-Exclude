module

public import GIReduce.LogSquared.Positions.TreePassiveRoundImages

@[expose] public section

/-!
# A central kernel lifts a primary image to a Sylow subgroup stable in the ambient group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B X : Type} [Group B] [Group X] {p : ℕ} [Fact p.Prime]
    (D : Subgroup B) (S : Sylow p D)

def sylowPart := (S : Subgroup D).map D.subtype

omit [Fact p.Prime] in
theorem sylowPart_primary : IsPGroup p (sylowPart D S) :=
  S.isPGroup.map D.subtype

variable [Finite B] (f : B →* X) (h : IsPGroup p (D.map f)) (hc : D ⊓ f.ker ≤ center B)
include h hc in
theorem sylowPart_fill (x : B) (hx : x ∈ D) :
    ∃ y ∈ sylowPart D S, y⁻¹ * x ∈ center B := by
  let g : D →* D.map f := (f.comp D.subtype).codRestrict _ (fun z => mem_map_of_mem _ z.property)
  have ho : Surjective g := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  have hu : (S : Subgroup D).map g = ⊤ := by
    rw [← Sylow.coe_mapSurjective ho]
    exact top_unique (IsPGroup.le_sylow_of_normal (h.to_subgroup _) _)
  have hm : g ⟨x,hx⟩ ∈ (S : Subgroup D).map g := hu.ge trivial
  obtain ⟨y,hy,he⟩ := hm
  have he' : f y.val = f x := congrArg Subtype.val he
  refine ⟨y.val,mem_map_of_mem _ hy,hc ⟨D.mul_mem (D.inv_mem y.property) hx,?_⟩⟩
  change f (y.val⁻¹ * x) = 1
  rw [map_mul,map_inv,he',inv_mul_cancel]

include h hc in
theorem sylowPart_max (Y : Subgroup B) (hy : Y ≤ D) (hp : IsPGroup p Y) :
    Y ≤ sylowPart D S := by
  have hn : Y.subgroupOf D ≤ normalizer (S : Set D) := by
    intro x _
    obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := sylowPart_fill D S f h hc x.val x.property
    have hm : z⁻¹ * x ∈ center D :=
      mem_center_iff.mpr fun a => Subtype.ext (mem_center_iff.mp he a.val)
    exact (mul_inv_cancel_left z x) ▸
      (normalizer (S : Set D)).mul_mem (le_normalizer hz) (center_le_normalizer _ hm)
  have hp' : IsPGroup p (Y.subgroupOf D) := hp.comap_subtype
  have hs : Y.subgroupOf D ≤ S.toSubgroup := sup_eq_right.mp
    (S.maximal_isPGroup.eq_of_ge (hp'.to_sup_of_normal_right' S.isPGroup hn) le_sup_right)
  exact (map_subgroupOf_eq_of_le hy).ge.trans (map_mono hs)

end Passive

end Mixed
end GI.LogSquared.Positions
end

