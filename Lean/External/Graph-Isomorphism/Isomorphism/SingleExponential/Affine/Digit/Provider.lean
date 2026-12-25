module

public import Isomorphism.Quartic.Affine.Digit.Provider
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Digit.Advance
public import Isomorphism.SingleExponential.Affine.Digit.Execution
public import Isomorphism.SingleExponential.Affine.Digit.Interface
public import Isomorphism.SingleExponential.Affine.Short.Provider

@[expose] public section

/-!
# The digit routine for the fixed short-intersection engine
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

theorem singleExponentialRuns (i : ℕ) (solve : Solvable.Solver) : SingleExponentialRuns i GI.Quartic.Inflation.engine :=
  Cursor.singleExponentialExecute (singleExponentialAdvances solve (Descent.singleExponentialIntersections i (1+i)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit
