module

public import GIReduce.Bound.Ordinary.Enlarge.Guide
public import GIReduce.Bound.Height.Rows.Supplement

@[expose] public section

/-!
# Restoration on the computed rows of a height layer

The upper potential bound is needed only for full row images. The
proper-image condition is separate, to allow different estimates at
the two stages. The recovered frame retains the restricted top and
bounds its largest local order by that of the original task.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Tasks GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)

variable (b : Bool) (h : x.Contains b) (A : (x.presented b).Side)
    (z : GeneratorCoset A.presented.grouped.P.hull)

theorem restore_size :
    let H := A.presented.grouped.frame z
    H.Exact ∧ H.topLog ≤ F.topLog ∧ H.maxLog ≤ F.maxLog ∧
      H.taskMass ≤ ∑ r, mass (x.P b r) := by
  exact ⟨A.presented.grouped.frame_exact z,
    (A.presented.grouped.frame_top z).le.trans x.top_order,
    A.order_bound z (x.row_log b),A.mass_bound z⟩

include h in
theorem paid_source (hu : ∀ r, x.Preserves b r (height (x.Parent b r) - 1))
    (hp : ∀ r, A.row r ≠ ⊤ → Nontrivial (A.row r) →
      potential (A.row r) + 1/2^15 ≤ F.taskPotential)
    (r : x.Row b) : A.PaidAt (F.taskPotential - 1/2^15) r := by
  refine ⟨fun hne hn => le_sub_iff_add_le.mpr (hp r hne hn),fun _ => ?_⟩
  refine ⟨x.core b r h,?_,(x.homogeneous b r h).perfect,?_,?_⟩
  · exact x.core_normal b r h
  · intro N hn hne
    exact @core_le d j F x b r h N hn hne
  intro hn
  exact le_sub_iff_add_le.mpr (x.upper_task b r h (hu r) hn)

include h in
theorem restore_step (hu : ∀ r, x.Preserves b r (height (x.Parent b r) - 1))
    (hp : ∀ r, A.row r ≠ ⊤ → Nontrivial (A.row r) →
      potential (A.row r) + 1/2^15 ≤ F.taskPotential)
    (hm : 0 < (A.presented.grouped.frame z).taskMass) :
    Label.Step (A.presented.grouped.frame z).taskLabel F.taskLabel :=
  A.child_step z F (x.paid_source b h A hu hp) hm

include h in
theorem restore_mass {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h)) :
    (A.presented.grouped.frame z).taskMass ≤ C * F.activeMass b :=
  (A.mass_bound z).trans (x.sum_rows b h hm)

end GI.Faithful.Ordinary.Frame.RowSource
