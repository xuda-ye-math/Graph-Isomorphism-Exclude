module

public import GIReduce.Bound.Ordinary.Elementary.Delta
public import GIReduce.Bound.Ordinary.Elementary.Differences

@[expose] public section

/-!
# Effective supporting spaces

Instead of finding an intersection with a large subgroup, list the
differences caused by one local generating list. This smaller space
is enough to support every active type. Correlation of the slices
does not affect the construction.
-/

namespace GI.Faithful.Ordinary.Elementary.Slots

open GI.Faithful.Layer GI.FiniteAlgebra
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Frame j) (B U : Slice j.base)
    [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group)

abbrev original : LinearRight (ZMod (B.characteristic U)) j.cover.group (Space B U) := action B U

abbrev rows (i : Fin F.m) := Delta.rows (original B U) (B.chart U) (F.coverGens i)

abbrev moved (i : Fin F.m) := Delta.span (original B U) (B.chart U) (F.coverGens i)

theorem row_bound (i : Fin F.m) : (rows F B U i).length ≤ j.measure^4 := by
  rw [rows,Delta.length,show 4 = 2+2 from rfl,pow_add]
  exact Nat.mul_le_mul (F.coverGens_length i)
    ((B.chart_size U).1.trans (Nat.pow_le_pow_left j.degree_le_measure _))

theorem contains (i : Fin F.m) :
    F.Part i ≤ (Delta.fixed (original B U) (moved F B U i)).map j.cover.project := by
  rw [← F.coverGens_spec i,listGroup_map]
  exact Subgroup.map_mono (Delta.generated _ _ _)

include hb in
theorem fixed_of_part (i : Fin F.m) {g : j.cover.group} (hg : j.cover.project g ∈ F.Part i) :
    g ∈ Delta.fixed (original B U) (moved F B U i) := by
  let S := Delta.fixed (original B U) (moved F B U i)
  have ht : j.cover.project.ker ≤ S := by
    intro u hu x
    rw [show (original B U).act u x = x from zero B U hb u hu x,sub_self]
    exact Submodule.zero_mem _
  have hm : g ∈ (S.map j.cover.project).comap j.cover.project :=
    contains F B U i hg
  rwa [Subgroup.comap_map_eq,sup_eq_left.mpr ht] at hm

theorem moved_le (hu : U.group ≤ F.kernel) (i : Fin F.m) :
    moved F B U i ≤ piece F B U hb i := by
  apply Delta.minimal
  intro g hg x
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact one_difference F B U hb hu i a x

include hb in
theorem moved_transport (i : Fin F.m) (g : j.cover.group) :
    (moved F B U i).map ((original B U).act g) ≤ moved F B U ((F.slots g)⁻¹ i) := by
  apply Delta.move
  intro a ha
  apply fixed_of_part F B U hb
  have hh : j.cover.project a ∈ F.Part i := by
    rw [← F.coverGens_spec i,listGroup_map]
    exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ha)
  have he := F.conjugate_part g⁻¹ i hh
  rwa [map_inv,map_inv,inv_inv,← map_inv j.cover.project,← map_mul,← map_mul] at he

include hb in
theorem moved_eq (i : Fin F.m) (g : j.cover.group) :
    (moved F B U i).map ((original B U).act g) = moved F B U ((F.slots g)⁻¹ i) := by
  refine le_antisymm (moved_transport F B U hb i g) ?_
  intro y hy
  have h := moved_transport F B U hb ((F.slots g)⁻¹ i) g⁻¹ ⟨y,hy,rfl⟩
  rw [map_inv,inv_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h
  exact ⟨_,h,(original B U).vectors.inv_act y g⟩

include hb in
theorem all_moved (g : F.kernel) (x : Space B U) :
    (original B U).act g.val x - x ∈ ⨆ i, moved F B U i := by
  let S := Delta.fixed (original B U) (⨆ i, moved F B U i)
  have ht : j.cover.project.ker ≤ S := by
    intro u hu y
    rw [show (original B U).act u y = y from zero B U hb u hu y,sub_self]
    exact Submodule.zero_mem _
  have he : F.kernel ≤ S := by
    have hp : F.project.range = F.kernel.map j.cover.project := by
      rw [Frame.project,MonoidHom.range_comp,Subgroup.range_subtype]
    rw [← sup_eq_left.mpr ht,← Subgroup.comap_map_eq,← Subgroup.map_le_iff_le_comap,
      ← hp,← F.join_parts]
    apply iSup_le
    intro i
    apply (contains F B U i).trans
    apply Subgroup.map_mono
    intro a ha y
    exact (le_iSup (moved F B U) i) (ha y)
  exact he g.property x

end GI.Faithful.Ordinary.Elementary.Slots
