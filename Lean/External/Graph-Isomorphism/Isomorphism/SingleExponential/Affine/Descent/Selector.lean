module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Selector
public import GIReduce.Bound.SingleExponential.Inflation.Projection
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Descent.Routine

@[expose] public section

/-!
# Compiling the ordered selector on all positive descent packets
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula GI.RAM.Quartic GI.Vector.Affine GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ}

theorem policy_selects_singleExponential (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (tw : Nonunit.Twist) : SingleExponentialSelects (policy L s) := by
  intro α e k
  exact Flow.word (selector_word tw e (Restrict.input _))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
