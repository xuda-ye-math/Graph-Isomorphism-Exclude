module

public import GIReduce.Abelian.Heavy.Central.Correct

@[expose] public section

/-!
# Short lists from a diagram of simple projections

To generate the center, intersect the simple kernels in the restricted
cover. To generate the centralizer, take the kernel of the symbol action
in the whole cover. Both procedures compress their results.
-/

namespace GI.Abelian.Heavy.Compute.Central.Board

open GI.Height.Compute GI.Service Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
  (F : Board G X)

def inner : List G :=
  (intersect (F.domain.restrict F.W) F.gens F.factors.maps).map F.W.subtype

theorem inner_length : F.inner.length ≤ Fintype.card X ^ 2 := by
  rw [inner, List.length_map]
  exact intersect_short _ _ _

theorem inner_eq : listGroup F.inner = F.W ⊓ F.marked.ker := by
  rw [inner, listGroup_map]
  ext g
  rw [Subgroup.mem_map, mem_inf]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [intersect_iff] at hw
    exact ⟨w.property, MonoidHom.mem_ker.mpr ((F.inner_iff w).mpr fun i =>
      hw.2 _ (F.factors.maps.get_mem i))⟩
  rintro ⟨hg, hm⟩
  let w : F.W := ⟨g, hg⟩
  refine ⟨w, ?_, rfl⟩
  rw [intersect_iff, F.generated]
  refine ⟨mem_top _, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
  exact (F.inner_iff w).mp (MonoidHom.mem_ker.mp hm) i

def ambient (s : List G) : List G :=
  F.domain.reduce (F.domain.ρ.kernelList (RightAction.ofPerm F.marked)
    F.domain.points F.points s)

theorem ambient_length (s : List G) : (F.ambient s).length ≤ Fintype.card X ^ 2 :=
  F.domain.reduce_bound _

theorem ambient_eq (s : List G) (hs : listGroup s = ⊤) :
    listGroup (F.ambient s) = F.marked.ker := by
  rw [ambient, F.domain.reduce_eq, RightAction.kernelList_correct _ _ _ _ _ F.covers,
    hs, top_inf_eq, RightAction.toPerm_ofPerm]
  exact RightAction.sum_base_of_faithful _ _ _ _ F.domain.covers F.domain.faithful _

end GI.Abelian.Heavy.Compute.Central.Board
