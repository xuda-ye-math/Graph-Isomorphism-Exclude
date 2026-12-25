module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Concrete
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Complete
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Realization
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

@[expose] public section

/-!
# The concrete affine vector leaf
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem principal_realized_enumeration : EnumerationLinearRoutine (linear main i) :=
  linear_realized_enumeration main i Solvable.solver

def enumerationConcrete (k : ℕ) :
    Linear.EnumerationVectorLeaf k i
      (fun d => (policy (linear main i) (nonlinear main i) d).solver) (priced main i) :=
  enumerationComplete _ _ (linear_priced main i) (principal_realized_enumeration main i) (nonlinear_realized_enumeration main i)

end GI.RAM.QuarticProjection.Inflation.Affine
