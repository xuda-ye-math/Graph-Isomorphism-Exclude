module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Supported.Weight
public import GITheory.Group.Height.Alignment.Classes

@[expose] public section

/-!
# Selecting linked rows and generating the late denominator

All choices used by the list computation are integer comparisons,
point tests and group operations on the original numbered domain.
Classification supplies the proof of the schedule, while the code for
the selection and all generated permutations is independent of it.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment GI.Service

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (A : (x.presented true).Side)

noncomputable def residuals (i : x.Row true) := A.presented.residualList (x.lateLevel i)

noncomputable def nulls (i : x.Row true) := (A.presented.nullNode i).gens

theorem nulls_eq (i : x.Row true) : listGroup (x.nulls A i) = A.projection.original.null i :=
  (A.presented.nullNode i).generated

noncomputable def selected := Copies.select A.projection (x.flag A) (x.residuals A) (x.nulls A)
  (List.finRange (x.layer true).count)

noncomputable def lateClass := Copies.sameClass A.projection (x.flag A) (x.residuals A) (x.nulls A)
  (List.finRange (x.layer true).count)

noncomputable def allRelations := Copies.generators A.projection (x.flag A) (x.residuals A) (x.nulls A)
  (List.finRange (x.layer true).count)

theorem allRelations_length :
    (x.allRelations A).length ≤ (x.layer true).count * j.degree^2 := by
  apply (Copies.residualLists_length A.projection _ (x.selected A) (x.residuals A)).trans
  apply (List.sum_le_length_nsmul _ (j.degree^2) ?_).trans
  · simp
  intro n hn
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hn
  exact A.presented.residual_short _

noncomputable def lateDomain : Domain A.projection.hull (Fin (F.degree + F.markCount true)) where
  ρ := RightAction.ofPerm A.presented.permutation
  faithful := by
    erw [RightAction.toPerm_ofPerm]
    exact A.presented.permutation_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

noncomputable def lateRelations := (x.lateDomain A).reduce (x.allRelations A)

theorem lateRelations_short :
    (x.lateRelations A).length ≤ (F.degree + F.markCount true)^2 := by
  simpa only [lateRelations,Fintype.card_fin] using
    (x.lateDomain A).reduce_bound (x.allRelations A)

variable (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (ha : x.Aligned true A)

theorem residuals_eq (i : x.Row true) :
    listGroup (x.residuals A i) =
      residual ((x.schedule main estimates h A ha).level i) A.projection.top.ker := by
  rw [residuals,A.presented.residualList_eq,x.lateLevel_eq]
  rfl

theorem selected_iff (i : x.Row true) :
    x.selected A i = true ↔ (x.schedule main estimates h A ha).links.Selected i :=
  (x.schedule main estimates h A ha).select_iff (x.flag A) (x.flag_iff A)
    (x.residuals A) (x.residuals_eq A main estimates h ha) (x.nulls A) (x.nulls_eq A)
    _ List.mem_finRange i

theorem lateClass_iff (i t : x.Row true) :
    x.lateClass A i t = true ↔ (x.schedule main estimates h A ha).links.Related i t :=
  (x.schedule main estimates h A ha).sameClass_iff (x.flag A) (x.flag_iff A)
    (x.residuals A) (x.residuals_eq A main estimates h ha) (x.nulls A) (x.nulls_eq A)
    _ List.mem_finRange i t

theorem lateRelations_eq :
    listGroup (x.lateRelations A) = (x.schedule main estimates h A ha).denominator := by
  rw [lateRelations,Domain.reduce_eq]
  exact (x.schedule main estimates h A ha).generators_eq (x.flag A) (x.flag_iff A)
    (x.residuals A) (x.residuals_eq A main estimates h ha) (x.nulls A) (x.nulls_eq A)
    _ List.mem_finRange

noncomputable def lateInput : A.presented.Late F.taskPotential where
  schedule := x.schedule main estimates h A ha
  relations := x.lateRelations A
  generated := x.lateRelations_eq A main estimates h ha

end GI.Faithful.Ordinary.Frame.RowSource
