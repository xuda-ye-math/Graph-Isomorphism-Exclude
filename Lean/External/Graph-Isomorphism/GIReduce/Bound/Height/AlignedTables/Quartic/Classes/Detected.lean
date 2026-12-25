module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Complete

@[expose] public section

/-!
# Detecting the classes of a scheduled side

The tests for both selection and membership in the same selected class use
the finite lists of residual and null generators. The cuts also use these
computed selections. The classification argument is used in the proofs of
the tests.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Alignment GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A)

noncomputable def classLabels : Names (x.layer true).count where
  same := x.lateClass A
  equiv := by
    have he := x.lateClass_iff A main estimates h ha
    have hr := (x.schedule main estimates h A ha).links.related_equivalence
    exact ⟨fun i => (he _ _).mpr (hr.refl i),
      fun hij => (he _ _).mpr (hr.symm ((he _ _).mp hij)),
      fun hij hjk => (he _ _).mpr (hr.trans ((he _ _).mp hij) ((he _ _).mp hjk))⟩

noncomputable def classes : Presented.Classes (x := A.presented) (x.schedule main estimates h A ha) where
  cuts := x.sideCuts main estimates h A ha
  detected := x.side_detected main estimates h A ha
  flags := x.selected_iff A main estimates h ha
  removed := x.selected_removed main estimates h A ha
  labels := x.classLabels main estimates h A ha
  related := x.lateClass_iff A main estimates h ha

end GI.Faithful.Ordinary.Frame.RowSource
