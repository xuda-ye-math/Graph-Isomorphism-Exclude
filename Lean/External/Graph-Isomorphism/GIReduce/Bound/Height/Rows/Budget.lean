module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Rows.Supplement
public import GITheory.Group.Height.Proper.Budget

@[expose] public section

/-!
# A common budget for proper and full row projections

The larger row coefficient uses the sharper logarithmic comparison.
Both alternatives still satisfy the decrement in the task rank.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Height.Proper

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (r : x.Row false) (h : x.Contains false)

theorem first_budget
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hm : mass (x.P false r) ≤ 20480 * mass (x.core false r h))
    {A : Subgroup (x.P false r)} (ha : A ⊔ x.core false r h = ⊤)
    (hne : A ≠ ⊤) (hnt : Nontrivial A) :
    potential A + 1/2^15 ≤ F.taskPotential := by
  have hp := x.parent_height false r
  have hu := x.upper_at false r h (x.preserves models estimates false r _)
  have he := (x.homogeneous false r h).proper_budget ha hne hnt
    (x.cheap models estimates r) hu
    (fun a => by rw [Nat.sub_add_cancel hp]; exact x.row_paid models estimates false r h a)
    hm (Nat.sub_add_cancel hp).le (x.row_mass false r)
  exact (le_sub_iff_add_le.mp he).trans (F.part_potential _)

theorem first_side_budget
    (models : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hm : mass (x.P false r) ≤ 20480 * mass (x.core false r h))
    (A : (x.presented false).Side) (ha : x.Aligned false A)
    (hne : A.row r ≠ ⊤) (hnt : Nontrivial (A.row r)) :
    potential (A.row r) + 1/2^15 ≤ F.taskPotential :=
  x.first_budget r h models estimates hm (x.supplement false r h A ha) hne hnt

theorem first_outer_budget
    (ho : mass (Simple.Outer (x.T false r)) ≤ 20351 * mass (x.T false r)) :
    mass (x.P false r) ≤ 20480 * mass (x.core false r h) :=
  x.row_scaled false r h ho

end GI.Faithful.Ordinary.Frame.RowSource
