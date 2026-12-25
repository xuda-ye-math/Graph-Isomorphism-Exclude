module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Rows.Budget
public import GITheory.Group.Height.Proper.Classified

@[expose] public section

/-!
# Classified row bounds for the concrete presentation

The automorphism bound follows from the explicit classification.
No row-size certificate needs to be supplied by the algorithm.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (models : GI.CFSG.Factors)

include models

theorem classified_size (b : Bool) (r : x.Row b) (h : x.Contains b) :
    mass (x.P b r) ≤ 20480 * mass (x.core b r h) :=
  (x.homogeneous b r h).classified_size models (x.core_centralizer b r h)

theorem classified_total (b : Bool) (h : x.Contains b) :
    ∑ r, mass (x.P b r) ≤ 20480 * ∑ i, mass (F.Part i) :=
  x.total_rows b h (fun r => x.classified_size models b r h)

variable (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (r : x.Row false) (h : x.Contains false)

include estimates h

theorem first_classified {A : Subgroup (x.P false r)} (ha : A ⊔ x.core false r h = ⊤)
    (hne : A ≠ ⊤) (hnt : Nontrivial A) :
    potential A + 1/2^15 ≤ F.taskPotential :=
  x.first_budget r h models estimates (x.classified_size models false r h) ha hne hnt

theorem first_side_classified (A : (x.presented false).Side) (ha : x.Aligned false A)
    (hne : A.row r ≠ ⊤) (hnt : Nontrivial (A.row r)) :
    potential (A.row r) + 1/2^15 ≤ F.taskPotential :=
  x.first_classified models estimates r h (x.supplement false r h A ha) hne hnt

end GI.Faithful.Ordinary.Frame.RowSource
