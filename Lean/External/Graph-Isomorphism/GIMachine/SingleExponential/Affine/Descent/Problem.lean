module

public import GIMachine.Quartic.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A common capacity for affine descent

The child packets inherit the original d and N fields, so this bound
does not depend on the depth of the recursion.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem

def singleExponentialCap {i : ℕ} (z : Problem i) := GI.SingleExponential.Inflation.capacity z.d i z.N

end GI.RAM.First.Quartic.Inflation.Affine.Descent.Problem
