module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Assemble
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Descent.Result
public import Isomorphism.Enumeration.Affine.Descent.Routine
public import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Dispatch
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Selector
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Vector
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

@[expose] public section

/-!
# The affine singleton program
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.Quartic

variable {i k b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b) (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine)
    (tw : Nonunit.Twist)

def enumerationExecute (k : ℕ) (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine)
    (tw : Nonunit.Twist) : EnumerationSolver k i (policy L s) :=
  enumerationSolver _ (policy_selects_enumeration L s tw) (policy_simple_enumeration L s hp hs) k

def enumerationAssembled (hL : ∀ d, (L d).Priced b) (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine)
    (tw : Nonunit.Twist) :
    Linear.EnumerationVectorLeaf k i (fun d => (policy L s d).solver) (policy_priced L s hL) :=
  enumerationVector (policy L s) (policy_priced L s hL) (enumerationExecute L s (k+1) hp hs tw)

end GI.RAM.QuarticProjection.Inflation.Affine
