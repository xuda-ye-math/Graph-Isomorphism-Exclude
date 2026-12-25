module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCoverSeeds

@[expose] public section

/-!
# Assemble the generating rows for the paired product by single-coordinate inclusions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service Function Subgroup
variable {I B R : Type} [Fintype I] [DecidableEq I] [Group R]
    {T : I → Type} [∀ i, Group (T i)] (u : List I) (a : ∀ i, List (B × T i)) (r : List (B × R))

def joinRows : List (B × ((∀ i, T i) × R)) :=
  (u.flatMap fun i => (a i).map fun e => (e.1, (Pi.mulSingle i e.2, 1))) ++
    r.map fun e => (e.1, (1, e.2))

theorem joinRows_top (hu : ∀ i, i ∈ u) (ha : ∀ i, listGroup ((a i).map Prod.snd) = ⊤)
    (hr : listGroup (r.map Prod.snd) = ⊤) :
    listGroup ((joinRows u a r).map Prod.snd) = ⊤ := by
  let L := listGroup ((joinRows u a r).map Prod.snd)
  suffices (⊤ : Subgroup (∀ i, T i)).prod (⊤ : Subgroup R) ≤ L by
    rw [top_prod_top] at this
    exact top_unique this
  apply prod_le_iff.mpr
  constructor
  · rw [map_le_iff_le_comap,← pi_top]
    apply pi_le_iff.mpr
    intro i
    rw [← ha i,map_le_iff_le_comap,listGroup]
    apply (closure_le _).mpr
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    apply Subgroup.subset_closure
    exact List.mem_map.mpr ⟨(e.1,(Pi.mulSingle i e.2,1)),List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, hu i,List.mem_map.mpr ⟨e,he,rfl⟩⟩),rfl⟩
  · rw [← hr,map_le_iff_le_comap,listGroup]
    apply (closure_le _).mpr
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact Subgroup.subset_closure (show ((1 : ∀ i, T i), e.2) ∈
      (joinRows u a r).map Prod.snd from List.mem_map.mpr
        ⟨(e.1,(1,e.2)),List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩),rfl⟩)

omit [Fintype I] in
theorem joinRows_length :
    (joinRows u a r).length = (u.map fun i => (a i).length).sum + r.length := by
  simp only [joinRows,List.length_append,List.length_flatMap,List.length_map]

end Passive

end Mixed
end GI.LogSquared.Positions
end

