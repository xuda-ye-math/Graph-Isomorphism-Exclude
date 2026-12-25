module

public import Isomorphism.Quartic.Affine.Digit.Execution
public import Isomorphism.Quartic.Affine.Short.Provider

@[expose] public section

/-!
# The digit routine for the fixed short-intersection engine

Only the scalar affine computation is supplied here. The short-domain
permutation comparison is the concrete intersection program, with
degree exponent 1 + i from the marked coset bound.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

theorem runs (i : ℕ) (solve : Solvable.Solver) : Runs i GI.Quartic.Inflation.engine :=
  Cursor.execute (advances solve (Descent.intersections i (1+i)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit

