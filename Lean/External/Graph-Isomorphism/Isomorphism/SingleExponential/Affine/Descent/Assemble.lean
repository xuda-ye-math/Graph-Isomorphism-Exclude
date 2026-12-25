module

public import Isomorphism.SingleExponential.Affine.Descent.Result
public import Isomorphism.SingleExponential.Affine.Descent.Perfect
public import Isomorphism.SingleExponential.Affine.Descent.Selector
public import GIMachine.Quartic.Affine.Twisted.Complete

@[expose] public section

/-!
# Descent from the two simple-module routines

The same selector computes invariant cuts at every positive node.
The RAM descent retains the replies in the order returned by the
two simple-module routines, which are both charged at the original
input capacity.
-/

noncomputable section
namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine GI.RAM.Quartic

variable {i : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

def assembledSingleExponential (k : ℕ) (hp : SingleExponentialLinearRoutine L)
    (hs : s.backend.singleExponentialRoutine) : SingleExponentialSolver k i (policy L s) :=
  singleExponentialSolver _ (policy_selects_singleExponential L s Nonunit.twisted)
    (policy_simple_singleExponential L s hp hs) k

end GI.RAM.First.Quartic.Inflation.Affine.Descent
