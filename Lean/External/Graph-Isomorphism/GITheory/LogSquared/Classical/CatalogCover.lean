module

public import GITheory.LogSquared.Classical.Ladder
public import CFSG.Open.StatedDefs

@[expose] public section

/-!
# Central kernels and sections for the natural matrix covers
-/

namespace GI.LogSquared.Classical.Twist.Data
open CFSG.Open
open scoped MatrixGroups
open Matrix

theorem scalar_kernel {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (H : Subgroup (GL ι F)) :
    (QuotientGroup.mk' ((StatedScalars ι F).subgroupOf H)).ker ≤ Subgroup.center H := by
  rw [QuotientGroup.ker_mk']
  intro x hx
  have h : x.val ∈ Subgroup.center (GL ι F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp h y.val)

structure CatalogCover {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (H : Subgroup (GL ι F)) : Prop where
  perfect : Group.IsPerfect H
  simple : IsSimpleGroup (StatedProj H)
  split : CentralSections.{0} H

theorem nonscalar_image {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    {H : Subgroup (GL ι F)} (g : H) (h : ¬ ∃ a : F, ∀ x : ι → F, g • x = a • x) :
    QuotientGroup.mk' ((StatedScalars ι F).subgroupOf H) g ≠ 1 := by
  intro he
  have hk : g ∈ (QuotientGroup.mk' ((StatedScalars ι F).subgroupOf H)).ker := he
  rw [QuotientGroup.ker_mk'] at hk
  obtain ⟨a,ha⟩ := hk
  apply h
  refine ⟨a.val,fun x => ?_⟩
  change g.val.val *ᵥ x = a.val • x
  change _ = g.val at ha
  rw [← ha]
  change (Matrix.scalar ι a.val) *ᵥ x = _
  funext i
  simp [Matrix.scalar,Matrix.mulVec_diagonal]

end GI.LogSquared.Classical.Twist.Data
