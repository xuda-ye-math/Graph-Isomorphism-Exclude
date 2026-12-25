module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Core
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

/-!
# The residual quotient of a relative core

The radical of the centralizer, taken inside the kernel, is characteristic
in that centralizer. Its image is normal in the ambient group, so the
maximality clause for the relative core applies to its derived series.
-/

namespace GI.Quartic

open Subgroup

variable {G : Type*} [Group G] {K : Subgroup G} [K.Normal] {A E : Subgroup K}

theorem ambient_characteristic {N : Subgroup K} [(N.map K.subtype).Normal]
    (D : Subgroup N) [D.Characteristic] :
    ((D.map N.subtype).map K.subtype).Normal := by
  constructor
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ g
  let v : MulAut K := MulAut.conjNormal g
  have h : N.map v.toMonoidHom = N := by
    apply Subgroup.map_injective K.subtype_injective
    have he := Normal.map_conj_eq (N.map K.subtype) g
    rw [Subgroup.map_map] at he ⊢
    exact he
  let u : MulAut N := (v.subgroupMap N).trans (MulEquiv.subgroupCongr h)
  have hy := (characteristic_iff_le_comap.mp (inferInstance : D.Characteristic) u) hx
  exact ⟨_,⟨u x,hy,rfl⟩,rfl⟩

namespace RelativeCore

variable (h : RelativeCore K A E)
include h

theorem solvable_le (N : Subgroup K) [(N.map K.subtype).Normal] [Group.IsSolvable N]
    (hn : N ≤ centralizer (E : Set K)) : N ≤ A := by
  obtain ⟨n,he⟩ := Group.IsSolvable.solvable (G := N)
  have hu : (Subgroup.derivedSeries N n).map N.subtype ≤ A := by rw [he,Subgroup.map_bot]; exact bot_le
  clear he
  induction n with
  | zero => rwa [Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range] at hu
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator] at hu
    exact ih (h.maximal _ (ambient_characteristic _) ((map_subtype_le _).trans hn) hu)

variable [Finite K]

theorem radical_le (N : Subgroup (centralizer (E : Set K))) [N.Normal] [Group.IsSolvable N] :
    N ≤ A.subgroupOf (centralizer (E : Set K)) := by
  let C := centralizer (E : Set K)
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup C)
  have := h.stable
  have : (C.map K.subtype).Normal := ambient_centralizer
  have := c.intersection_characteristic
  have := ambient_characteristic c.intersection
  have : Group.IsSolvable (c.intersection.map C.subtype) :=
    Group.isSolvable_of_surjective (C.subtype.subgroupMap_surjective _)
  have hle := h.solvable_le (c.intersection.map C.subtype) (map_subtype_le _)
  exact le_trans (c.le_intersection N) (map_le_iff_le_comap.mp hle)

theorem radicalFree [A.Normal] : RadicalFree (Linear.Core.residual A E) := by
  have hs : Group.IsSolvable (A.subgroupOf (centralizer (E : Set K))) := by
    have := h.abelian
    exact Group.isSolvable_of_surjective (f := (subgroupOfEquivOfLe h.central).symm.toMonoidHom)
      (subgroupOfEquivOfLe h.central).symm.surjective
  exact RadicalFree.quotient _ (fun N _ _ => h.radical_le N)

omit [K.Normal] [Finite K] in
theorem central_ker [A.Normal] :
    (QuotientGroup.mk' (A.subgroupOf (centralizer (E : Set K)))).ker ≤
      Subgroup.center (centralizer (E : Set K)) := by
  rw [QuotientGroup.ker_mk']
  intro a ha
  exact mem_center_iff.mpr fun x => Subtype.ext (mem_centralizer_iff.mp x.property _ (h.le ha)).symm

end RelativeCore

end GI.Quartic
