module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Cell

@[expose] public section

/-!
# Kernel descriptions of the two block ideals

The distinguished diagonal projection selects the first block column.
Its complement on the left selects all rows indexed by arrivals.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths.CellInput

open GI.Auxiliary.Residue

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W}
    [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
    (I : CellInput P R x y)

theorem spaceU_kernel : I.spaceU = LinearMap.ker (LinearMap.mulRight F (I.diagP 1 0)) := by
  ext M
  change (∀ i, M i none = 0) ↔ M * I.diagP 1 0 = 0
  constructor
  · intro h
    ext i j
    cases j <;> simp [diagP, Matrix.mul_diagonal, h]
  · intro h i
    have := congrFun (congrFun h i) none
    simpa [diagP, Matrix.mul_diagonal] using this

theorem spaceL_kernel : I.spaceL = LinearMap.ker (LinearMap.mulLeft F (I.diagR 0 1)) := by
  ext M
  change (∀ l j, M (some l) j = 0) ↔ I.diagR 0 1 * M = 0
  constructor
  · intro h
    ext i j
    cases i <;> simp [diagR, Matrix.diagonal_mul, h]
  · intro h l j
    have := congrFun (congrFun h (some l)) j
    simpa [diagR, Matrix.diagonal_mul] using this

end GI.Auxiliary.SingleExponential.Operators.Paths.CellInput
