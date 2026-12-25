module

public import GIReduce.LogSquared.Coordinates.RightCosets

@[expose] public section

/-!
# Transferring the scan to the image without choosing formal lifts
-/

namespace GI.LogSquared.Coordinates

namespace RightCosets
open GI.Position.Batches

variable {G H : Type} [Group G] [Group H] {L : Subgroup G}
    {rs gs : List G} (f : G →* H) (hf : Function.Surjective f) (hk : f.ker ≤ L)

include hk in
theorem mem_image (g : G) : f g ∈ L.map f ↔ g ∈ L := by
  change g ∈ (L.map f).comap f ↔ _
  rw [Subgroup.comap_map_eq_self hk]

include hf hk in
theorem index : (L.map f).index = L.index := by
  rw [← Subgroup.index_comap_of_surjective _ hf,Subgroup.comap_map_eq_self hk]

include hf hk in
theorem image (out : Output L rs gs) :
    Output (L.map f) (rs.map f) (gs.map f) := by
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := hf h
    obtain ⟨r,hr,hg⟩ := out.covers g
    exact ⟨f r,List.mem_map_of_mem hr,by rw [← map_inv,← map_mul,mem_image f hk]; exact hg⟩
  · have h := out.distinct
    unfold Distinct List.Nodup at h ⊢
    rw [List.pairwise_map] at h
    rw [List.pairwise_map,List.pairwise_map]
    refine h.imp ?_
    intro a b hab he
    apply hab
    rw [cosets_iff]
    rw [cosets_iff,← map_inv,← map_mul,mem_image f hk] at he
    exact he
  · rw [listGroup_map,out.generated]

end RightCosets

end GI.LogSquared.Coordinates

