module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Cheap
public import GIReduce.Bound.Height.Meeting.Bounds

@[expose] public section

/-!
# The common cuts on actual late rows

A single side's selection controls the ordinary request. The
computational data are the selection bits and the integer levels.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment GI.Faithful.Linked Subgroup

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)
    (C : (x.presented true).Common)

noncomputable def commonCuts : C.presented.Cuts where
  select := x.selected A
  level := x.lateLevel
  flags q i := by
    apply Bool.eq_iff_iff.mpr
    rw [x.selected_iff A main estimates h ha,x.selected_iff A main estimates h ha]
    exact ((x.schedule main estimates h A ha).selected q.val i).symm
  stable q i := by
    rw [x.lateLevel_eq,x.lateLevel_eq]
    exact (x.schedule main estimates h A ha).stable q.val i

theorem common_level :
    (x.commonCuts main estimates h A ha C).level = (x.schedule main estimates h A ha).level :=
  funext x.lateLevel_eq

include main estimates in
theorem source_height (i : x.Row true) :
    height (A.presented.Source i) ≤ x.cutoff i + 1 := by
  rw [height.congr (A.identify i),cutoff,Nat.sub_add_cancel (x.parent_height true i)]
  exact (height.subgroup_of_estimates main estimates (A.row i)).trans
    (x.row_height main estimates true i)

theorem common_cheap (hi : C.Inside A) :
    (x.commonCuts main estimates h A ha C).Cheap F.taskPotential := by
  refine hi.cheap (x.schedule main estimates h A ha) main estimates _
    (x.selected_iff A main estimates h ha) (fun i => ↥(x.Parent true i)) ?_ ?_ (fun i => F.part_potential _)
  · intro i
    change x.lateLevel i + 1 ≤ height (x.Parent true i)
    rw [x.lateLevel_eq,cutoff,Nat.sub_add_cancel (x.parent_height true i)]
  intro i
  exact (mass.congr (A.identify i)).le.trans ((mass.mono (A.row i)).trans (x.row_mass true i))

include main estimates h in
theorem subgroup_center (i : x.Row true) (S : Subgroup (x.P true i)) :
    center (residual (x.cutoff i) S) = ⊥ := by
  obtain ⟨ht,hII⟩ := x.late_type i
  have h5 := (by decide : 5 ≤ 9).trans ht
  obtain ⟨e⟩ := (letters_mem h5).2
  exact row_centerless main estimates h5 (mt (typeI_alt h5 e).mpr hII) e
    (x.homogeneous true i h) (x.upper_at true i h (x.preserves main estimates true i _))
    (fun a => by rw [Nat.sub_add_cancel (x.parent_height true i)]
                 exact x.row_paid main estimates true i h a) S

include main estimates h in
theorem common_center (i : x.Row true) :
    center (residual (x.cutoff i) (C.presented.Source i)) = ⊥ := by
  let f := ((x.presented true).concrete i).toMonoidHom.comp (C.row i)
  have hf : Function.Injective f :=
    ((x.presented true).concrete i).injective.comp (C.row_injective i)
  exact center_pullback f.rangeRestrict
    (fun _ _ he => hf (congrArg Subtype.val he)) f.rangeRestrict_surjective
    (x.subgroup_center main estimates h i f.range)

set_option maxHeartbeats 700000 in
theorem common_profile (hi : C.Inside A) (hc : hi.Covers (x.schedule main estimates h A ha))
    (z : A.projection.hull) :
    (x.commonCuts main estimates h A ha C).Profile
      (x.schedule main estimates h A ha).links hi.embed
      (hi.shifted (x.schedule main estimates h A ha) z) := by
  refine hi.profile _ main estimates hc (x.source_height main estimates A)
    _ (x.common_level main estimates h A ha C)
    (fun i => (x.selected_iff A main estimates h ha i).mpr) ?_ z
  intro i _
  rw [x.common_level main estimates h A ha C]
  exact x.common_center main estimates h C i

end GI.Faithful.Ordinary.Frame.RowSource
