module

public import Isomorphism.Quartic.Affine.Short.Provider
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Short.Interface
public import Isomorphism.SingleExponential.Affine.Short.Routine

@[expose] public section

/-!
# The short-intersection service for the classified projection
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (engine)

theorem singleExponentialIntersections (i b : ℕ) : SingleExponentialIntersections i b engine :=
  ShortDomain.singleExponentialConcrete i b

end GI.RAM.First.Quartic.Inflation.Affine.Descent
