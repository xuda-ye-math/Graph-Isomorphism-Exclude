module

public import GIReduce.Position.Batches.Canonical
public import GIReduce.Auxiliary.SingleExponential.Rectangle.Adjustment
public import GITheory.Auxiliary.SingleExponential.Rectangle.Exact

@[expose] public section

/-!
# Canonical bases of coefficient images

The same procedure handles the simple images on the two one-sided
extensions and the possibly smaller images on the charged space.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F D T : Type*} [Field F] [Ring D] [Algebra F D]
    [AddCommGroup T] [Module F T] {m n : ℕ} (π : D →ₐ[F] RowEnd F T)
    (d : Basis (Fin m) F D) (b : Basis (Fin n) F T)

def imageRows := ((List.finRange m).map d).map π.toLinearMap

theorem image_span : rowSpan F (imageRows π d) = π.range.toSubmodule := by
  rw [imageRows,row_span_map,rowSpan_basis,Submodule.map_top]
  rfl

variable [DecidableEq F]

def rangeBasis : IndexedBasis F π.range :=
  explicitBasis (rowEndBasis b) _ (imageRows π d) (image_span π d)

theorem range_size : (rangeBasis π d b).1 ≤ n*n := explicitBasis_length _ _ _ _

end GI.Auxiliary.SingleExponential.Rectangle
