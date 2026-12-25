module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Aligned
public import GIReduce.Bound.Ordinary.Enlarge.Terminal
public import GIReduce.Bound.Height.Rows.Budget

@[expose] public section

/-!
# One complete first-stage restoration estimate

The same proof applies to every starting coset. A zero-mass answer
passes the direct top test. A positive-mass child has strictly smaller
rank, with both local order and top order logarithms bounded by the
original frame. This estimate uses the row and outer-height budgets
explicitly.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Tasks GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)

variable (h : x.Contains false) (A : (x.presented false).Side)
    (ha : x.Aligned false A) (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hm : ∀ r, mass (x.P false r) ≤ 20480 * mass (x.core false r h))
    (z : GeneratorCoset A.presented.grouped.P.hull)

include models estimates ha hm

theorem first_step (hp : 0 < (A.presented.grouped.frame z).taskMass) :
    Label.Step (A.presented.grouped.frame z).taskLabel F.taskLabel :=
  x.restore_step false h A z (fun r => x.preserves models estimates false r _)
    (fun r => x.first_side_budget r h models estimates (hm r) A ha) hp

theorem first_restore (hd : 5 ≤ d) :
    let H := A.presented.grouped.frame z
    H.Exact ∧ H.topLog ≤ F.topLog ∧ H.maxLog ≤ F.maxLog ∧
      H.taskMass ≤ 20480 * F.activeMass false ∧
      ((H.taskMass = 0 ∧ H.Reached hd) ∨ (0 < H.taskMass ∧
        H.taskPotential + 1/2^15 ≤ F.taskPotential ∧ H.taskLabel.rank < F.taskLabel.rank)) := by
  obtain ⟨he,ht,hl,_⟩ := x.restore_size false A z
  exact ⟨he,ht,hl,x.restore_mass false h A z hm,
    F.edge _ hd (x.first_step h A ha models estimates hm z)⟩

include h in
omit hm in
theorem first_outer
    (ho : ∀ r, mass (Simple.Outer (x.T false r)) ≤ 20351 * mass (x.T false r))
    (hp : 0 < (A.presented.grouped.frame z).taskMass) :
    Label.Step (A.presented.grouped.frame z).taskLabel F.taskLabel :=
  x.first_step h A ha models estimates (fun r => x.first_outer_budget r h (ho r)) z hp

end GI.Faithful.Ordinary.Frame.RowSource
