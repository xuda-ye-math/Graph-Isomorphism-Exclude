module

public import GITheory.Auxiliary.SingleExponential.Central.Inverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Row action of the small representation

Multiplication of matrices in the tensor construction agrees with
composition in row order. In particular a scalar acts on the right
by ordinary scalar multiplication of every coordinate.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Rows

open GI.Position.Batches GI.Auxiliary.Projection Matrix MulOpposite
open scoped Matrix

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

def representation : Matrix I I F →* RowEnd F (I → F) where
  toFun M := op M.vecMulLinear
  map_one' := row_ext fun v => vecMul_one v
  map_mul' M N := row_ext fun v => (vecMul_vecMul v M N).symm

def action : GL I F →* (RowEnd F (I → F))ˣ := Units.map representation

theorem apply (M : GL I F) (v : I → F) : push v (action M) = v ᵥ* M.val := rfl

theorem scalar (c : Fˣ) (v : I → F) :
    push v (action (GeneralLinearGroup.scalar I c)) = c.val • v := by
  have he : Matrix.scalar I c.val = c.val • (1 : Matrix I I F) := by
    rw [scalar_apply,smul_eq_diagonal_mul,mul_one]
  change v ᵥ* Matrix.scalar I c.val = _
  rw [he,vecMul_smul,vecMul_one]

theorem entry (M : GL I F) (i j : I) :
    push (Pi.single i 1) (action M) j = M i j := by
  rw [apply,single_one_vecMul]
  rfl

end GI.Auxiliary.SingleExponential.Central.Rows
