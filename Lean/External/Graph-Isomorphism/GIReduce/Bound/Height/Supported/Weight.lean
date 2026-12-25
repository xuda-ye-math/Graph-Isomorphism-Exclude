module

public import GIReduce.Bound.Height.Supported.Lists
public import GITheory.Group.Height.Alignment.Mark

@[expose] public section

/-!
# Integer weights for the original ordinary task

The marking test uses the exact mass above each original local
kernel, including the alternating cap. The maximum has a padding
weight of one. Neither the logarithm nor the real potential is used
in the calculation.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Alignment GI.Vector.Affine.Search

variable {d : ℕ} {j : Internal d} (F : Frame j)

def weightNode (i : Fin F.m) : Node F.kernel (Fintype.card (Fin j.degree)) where
  group := (F.localMap i).ker
  normal := inferInstance
  gens := F.localKernel i
  generated := F.localKernel_eq i
  short := by simpa only [Fintype.card_fin] using F.localKernel_length i

def slotWeight (i : Fin F.m) :=
  GI.Abelian.Heavy.Compute.total F.heightDomain F.roots F.roots_generated (F.weightNode i)

theorem slotWeight_eq (i : Fin F.m) : F.slotWeight i = mass (F.Part i) :=
  GI.Abelian.Heavy.Compute.total_eq F.heightDomain F.roots F.roots_generated (F.weightNode i)
    (F.localOnto i) rfl

noncomputable def integerMax := maximumWeight (fun i => (F.filtration i).levels) F.slotWeight

theorem integerMax_pos : 0 < F.integerMax := maximumWeight_pos _ _

theorem log_integerMax : Real.logb 2 F.integerMax = F.taskPotential := by
  have hh : (fun i => (F.filtration i).levels) = (fun i => height (F.Part i)) :=
    funext F.filtration_height
  have hm : F.slotWeight = (fun i => mass (F.Part i)) := funext F.slotWeight_eq
  rw [integerMax,hh,hm,log_maximumWeight,taskPotential]
  apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
  exact funext fun i => by cases i <;> rfl

namespace RowSource

variable {F} (x : F.RowSource) (A : (x.presented true).Side)

noncomputable def lateLevel (r : x.Row true) := (F.filtration (x.slot true r)).levels - 1

theorem lateLevel_eq (r : x.Row true) : x.lateLevel r = x.cutoff r :=
  congrArg (· - 1) (F.filtration_height (x.slot true r))

noncomputable def flag (r : x.Row true) :=
  mark F.integerMax (A.presented.rowRun r).levels (A.presented.rowWeight r)

theorem flag_iff (r : x.Row true) :
    x.flag A r = true ↔ Marked (A.presented.Source r) F.taskPotential := by
  rw [flag,A.presented.rowHeight_eq,A.presented.rowWeight_eq]
  exact mark_iff F.integerMax_pos F.log_integerMax

end RowSource

end GI.Faithful.Ordinary.Frame
