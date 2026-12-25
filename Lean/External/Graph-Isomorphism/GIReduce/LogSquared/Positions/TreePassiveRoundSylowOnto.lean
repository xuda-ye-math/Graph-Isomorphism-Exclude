module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFixedSpace

@[expose] public section

/-!
# A normal primary subgroup under a central cover is covered by a normal primary subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B G : Type} [Group B] [Finite B] [Group G] (f : B →* G) {p : ℕ} [Fact p.Prime]

theorem sylow_image (D : Subgroup B) (S : Sylow p D) (h : IsPGroup p (D.map f)) :
    (sylowPart D S).map f = D.map f := by
  let g : D →* D.map f := (f.comp D.subtype).codRestrict _ (fun z => mem_map_of_mem _ z.property)
  have ho : Surjective g := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  have hu : (S : Subgroup D).map g = ⊤ := by
    rw [← Sylow.coe_mapSurjective ho]
    exact top_unique (IsPGroup.le_sylow_of_normal (h.to_subgroup _) _)
  refine le_antisymm (map_mono (map_subtype_le _)) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := (show (⟨x,hx⟩ : D.map f) ∈ (S : Subgroup D).map g from hu.ge trivial)
  exact ⟨y.val,mem_map_of_mem _ hy,congrArg Subtype.val he⟩

theorem lift_normal_primary (hf : Surjective f) (hc : f.ker ≤ center B)
    (N : Subgroup G) [N.Normal] (hn : IsPGroup p N) :
    ∃ P : Subgroup B, P.Normal ∧ IsPGroup p P ∧ P.map f = N := by
  let D := N.comap f
  have he : D.map f = N := map_comap_eq_self_of_surjective hf N
  let S : Sylow p D := Sylow.nonempty.some
  have h : IsPGroup p (D.map f) := he.symm ▸ hn
  exact ⟨sylowPart D S,sylowPart_normal D S f h (inf_le_right.trans hc),
    sylowPart_primary D S,(sylow_image f D S h).trans he⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

