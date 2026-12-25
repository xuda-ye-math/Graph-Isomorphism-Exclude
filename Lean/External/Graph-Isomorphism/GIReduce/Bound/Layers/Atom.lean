module

public import GITheory.Bound.Layers.Type
public import GIReduce.Bound.Layers.Slice

@[expose] public section

/-!
# An atom in a section of the original cover

Only the lifted permutation is needed from the simple subnormal
search. The normal closure of this permutation and the lower
generators is computed inside the whole cover.
-/

namespace GI.Faithful.Layer.Slice

open GI.Service GI.Tables.Fixed

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def image := (QuotientGroup.mk' B.group).subgroupMap U.group

theorem lower_eq (h : B.group ≤ U.group) :
    listGroup (liftList U.group B.gens (B.generated.le.trans h)) = (B.image U).ker := by
  rw [liftList_eq,B.generated,image,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

theorem nontrivial (h : B.group < U.group) : Nontrivial (B.factor U) := by
  apply (Subgroup.nontrivial_iff_ne_bot _).mpr
  intro he
  have hi := (Subgroup.map_eq_bot_iff _).mp he
  rw [QuotientGroup.ker_mk'] at hi
  exact h.not_ge hi

def pick (h : B.group < U.group) : {g : U.group // SimpleAt (B.image U g)} := by
  have := B.nontrivial U h
  let q := QuotientGroup.mk' B.group
  exact (J.domain.restrict U.group).atom (fullList U.group U.gens U.generated)
    (fullList_eq _ _ _) (q.subgroupMap U.group) (q.subgroupMap_surjective _)
    _ (B.lower_eq U h.le)

theorem outside (g : U.group) (h : SimpleAt (B.image U g)) : g.val ∉ B.group :=
  fun hg => h.1 (Subtype.ext (QuotientGroup.eq_one_iff _ |>.mpr hg))

def grow (g : J.cover.group) : Slice J where
  group := Subgroup.normalClosure {z | z ∈ g :: B.gens}
  normal := inferInstance
  gens := J.domain.normal J.cover.generators (g :: B.gens)
  generated := J.domain.normal_eq J.cover.generated _
  length := by
    simpa only [Fintype.card_fin] using J.domain.normal_bound J.cover.generators (g :: B.gens)

theorem mem_grow (g : J.cover.group) : g ∈ (B.grow g).group :=
  Subgroup.subset_normalClosure List.mem_cons_self

theorem le_grow (g : J.cover.group) : B.group ≤ (B.grow g).group := by
  rw [← B.generated,listGroup,Subgroup.closure_le]
  exact fun _ h => Subgroup.subset_normalClosure (List.mem_cons_of_mem g h)

theorem grow_le {g : J.cover.group} {K : Subgroup J.cover.group} [K.Normal]
    (h : B.group ≤ K) (hg : g ∈ K) : (B.grow g).group ≤ K := by
  apply Subgroup.normalClosure_le_normal
  rw [← B.generated,listGroup,Subgroup.closure_le] at h
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hg
  exact h hz

theorem spans (g : U.group) (he : U.group ≤ (B.grow g.val).group) :
    Component.Spans (B.image U g) := by
  intro N hn ha
  apply Subgroup.map_le_iff_le_comap.mpr
  apply he.trans
  apply B.grow_le _ ha
  exact (QuotientGroup.ker_mk' _).symm.le.trans ((QuotientGroup.mk' _).ker_le_comap _)

end GI.Faithful.Layer.Slice
