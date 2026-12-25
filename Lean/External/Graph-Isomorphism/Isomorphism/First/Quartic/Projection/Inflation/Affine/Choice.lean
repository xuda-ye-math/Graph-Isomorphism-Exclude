module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Policy
public import Isomorphism.Quartic.Affine.Principal.Solver
public import Isomorphism.Quartic.Affine.Induced.Ending
public import Isomorphism.Quartic.Affine.Nonprincipal.Direct.Semantic
public import GIMachine.Quartic.Affine.Letters.Search
public import GIReduce.Bound.Quartic.Inflation.Classified

@[expose] public section

/-!
# The ordered affine algorithms used by the quartic projection

The linear procedure enumerates the small faithful image in its
regular orbit order. The nonprincipal procedure uses capped local
orbits. Both pass the resulting generator lists directly to the next
descent stage. The automorphism estimate is the only classification
input used by these choices.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine stringPower engine_priced)

def autPower : ℕ := max 17408 ((2 * GI.CFSG.rootExponent)^2)

def ending (i : ℕ) : Principal.Ending autPower i :=
  Induced.ending Letters.images engine autPower i

def linearPower (i : ℕ) : ℕ := principalExponent autPower i stringPower

variable (main : GI.CFSG.Factors)

include main in
theorem automorphism (d : ℕ) : GI.Simple.ExceptionalAut.{0} d autPower := main.aut

def linear (i : ℕ) : ∀ d, LinearSolver d i :=
  (ending i).solver (automorphism main)

def nonlinear (i : ℕ) : Nonprincipal.Semantic i :=
  Nonprincipal.Semantic.direct i engine (automorphism main)

theorem linear_priced (i : ℕ) : ∀ d, (linear main i d).Priced (linearPower i) :=
  (ending i).priced (automorphism main)
    (Induced.ending_priced Letters.images engine autPower i engine_priced)

theorem priced (i d : ℕ) :
    (policy (linear main i) (nonlinear main i) d).solver.Priced (requestPower (linearPower i)) :=
  policy_priced _ _ (linear_priced main i) d

end GI.RAM.QuarticProjection.Inflation.Affine
