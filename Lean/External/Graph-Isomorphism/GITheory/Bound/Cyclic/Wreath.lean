module

public import GITheory.Bound.Intersection.WreathGenerators
public import GITheory.Bound.Cyclic.Cover

@[expose] public section

/-!
# Kernel generators in a power quotient of a wreath product

The outer permutation is unchanged. It suffices to place a generator
of the local denominator at one position at a time. No generators for
the outer symmetric group occur in this kernel.
-/

namespace GI.Wreath

variable {G H : Type} [Group G] [Group H] (q : ℕ) (l : List G)

def kerGenerators : List (Wreath G (Fin q)) :=
  (List.finRange q).flatMap fun i => l.map (singleMap G _ i)

theorem kerGenerators_length : (kerGenerators q l).length = q * l.length := by
  simp [kerGenerators,List.length_flatMap,List.map_const',List.sum_replicate]

theorem kerGenerators_exact (f : G →* H) (h : listGroup l = f.ker) :
    listGroup (kerGenerators q l) = (map (Fin q) f).ker := by
  let K := listGroup (kerGenerators q l)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have he : x ∈ f.ker := h ▸ Subgroup.subset_closure hx
    apply (map_kernel f _).mpr
    refine ⟨fun b => ?_,rfl⟩
    change (Pi.mulSingle i x : Fin q → G) b ∈ f.ker
    by_cases hb : b = i
    · simpa [hb] using he
    simp [hb]
  intro g hg
  obtain ⟨hb,ho⟩ := (map_kernel f g).mp hg
  have hs (i : Fin q) : listGroup l ≤ K.comap (singleMap G _ i) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  rw [factor g,ho,map_one,mul_one]
  change g.base ∈ K.comap (baseMap G _)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  exact hs i (h.symm ▸ hb i)

end GI.Wreath
