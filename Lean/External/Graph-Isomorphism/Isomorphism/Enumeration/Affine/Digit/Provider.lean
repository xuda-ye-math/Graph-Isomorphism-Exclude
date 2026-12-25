module

public import Isomorphism.Quartic.Affine.Digit.Provider
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Digit.Advance
public import Isomorphism.Enumeration.Affine.Digit.Execution
public import Isomorphism.Enumeration.Affine.Digit.Interface
public import Isomorphism.Enumeration.Affine.Short.Provider

@[expose] public section

/-!
# The digit routine for the fixed short-intersection engine
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

theorem enumerationRuns (i : ℕ) (solve : Solvable.Solver) : EnumerationRuns i GI.Quartic.Inflation.engine :=
  Cursor.enumerationExecute (enumerationAdvances solve (Descent.enumerationIntersections i (1+i)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit
