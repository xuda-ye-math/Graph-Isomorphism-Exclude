module

public import GIReduce.Bound.Height.Align.Upper

@[expose] public section

/-!
# Common ambient subgroup of a pair of lifts

Filter a pair list for agreement in the quotient. The two projected
lists then generate the same group after adjoining the denominator.
The filter is redundant on correct answers. It makes the construction
of all subsequent subgroup types independent of answer validity.
-/

namespace GI.Faithful.Layer.Slice

open Subgroup

variable {d : ℕ} {J : TopBase d} (L : Slice J)
    (w : GeneratorCoset (J.cover.group × J.cover.group))

abbrev pairMap : J.cover.group →* L.cover.denote := L.cover.project

theorem pairMap_ker : L.pairMap.ker = L.group := L.cover.ker_project

def agrees (u : J.cover.group × J.cover.group) := L.contains (u.2 * u.1⁻¹)

theorem agrees_iff (u : J.cover.group × J.cover.group) :
    L.agrees u ↔ L.pairMap u.1 = L.pairMap u.2 := by
  rw [agrees,contains_iff,← L.pairMap_ker,MonoidHom.mem_ker,map_mul,map_inv,
    mul_inv_eq_one,eq_comm]

def pairs := w.generators.filter L.agrees

def shift := if L.agrees w.rep then w.rep.2 * w.rep.1⁻¹ else 1

theorem shift_mem : L.shift w ∈ L.group := by
  unfold shift
  split
  · exact (L.contains_iff _).mp ‹_›
  · exact L.group.one_mem

def firstList := J.domain.reduce ((L.pairs w).map Prod.fst)
def secondList := J.domain.reduce ((L.pairs w).map Prod.snd)

theorem firstList_bound : (L.firstList w).length ≤ J.degree^2 := by
  simpa only [firstList,Fintype.card_fin] using J.domain.reduce_bound ((L.pairs w).map Prod.fst)

theorem secondList_bound : (L.secondList w).length ≤ J.degree^2 := by
  simpa only [secondList,Fintype.card_fin] using J.domain.reduce_bound ((L.pairs w).map Prod.snd)

theorem paired_images :
    (listGroup (L.firstList w)).map L.pairMap =
      (listGroup (L.secondList w)).map L.pairMap := by
  rw [firstList,secondList,Service.Domain.reduce_eq,Service.Domain.reduce_eq,
    ← listGroup_map,← listGroup_map,List.map_map,List.map_map]
  exact congrArg listGroup (List.map_congr_left fun u hu =>
    (L.agrees_iff u).mp (List.mem_filter.mp hu).2)

theorem common_group :
    listGroup (L.firstList w) ⊔ L.group = listGroup (L.secondList w) ⊔ L.group := by
  rw [← L.pairMap_ker,← comap_map_eq,← comap_map_eq,L.paired_images w]

variable {X Y : Set J.cover.group}
    (hw : w.solutions = pairedSet L.pairMap X Y)

include hw in
theorem shift_exact : L.shift w = w.rep.2 * w.rep.1⁻¹ := by
  have h : w.rep ∈ pairedSet L.pairMap X Y := hw ▸ mem_rightSet_self _ _
  simp only [shift,(L.agrees_iff _).mpr h.2.2,↓reduceIte]

include hw in
theorem pairs_exact : L.pairs w = w.generators := by
  apply List.filter_eq_self.mpr
  intro u hu
  have hr : w.rep ∈ pairedSet L.pairMap X Y := hw ▸ mem_rightSet_self _ _
  have hm : u*w.rep ∈ pairedSet L.pairMap X Y :=
    hw ▸ (show u*w.rep ∈ w.solutions from
      (mul_mem_rightSet _ _ _).mpr (Subgroup.subset_closure hu))
  apply (L.agrees_iff _).mpr
  have he := hm.2.2
  rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul,hr.2.2] at he
  exact mul_right_cancel he

include hw in
theorem firstList_exact :
    listGroup (L.firstList w) = (listGroup w.generators).map (MonoidHom.fst _ _) := by
  rw [firstList,Service.Domain.reduce_eq,L.pairs_exact w hw,← listGroup_map]
  rfl

include hw in
theorem secondList_exact :
    listGroup (L.secondList w) = (listGroup w.generators).map (MonoidHom.snd _ _) := by
  rw [secondList,Service.Domain.reduce_eq,L.pairs_exact w hw,← listGroup_map]
  rfl

end GI.Faithful.Layer.Slice
