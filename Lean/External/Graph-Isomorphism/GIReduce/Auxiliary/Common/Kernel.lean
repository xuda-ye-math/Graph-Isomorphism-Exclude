module

public import GIReduce.Auxiliary.Common.Preimage
public import GITheory.Auxiliary.Common.Generators

@[expose] public section

/-!
# Kernel image and history intersection from bases

A linear preimage in the physical algebra precedes evaluation in
the common algebra. Restrict the resulting list by the history rows.
The number of rows never exceeds the input basis length for D.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable [DecidableEq F] {m n k t : ℕ}
    (v : Basis (Fin n) F V) (a : Basis (Fin m) F A.coeff)
    (d : Basis (Fin k) F R.D) (b : Basis (Fin t) F M)

def coeffRows := ((List.finRange m).map a).map A.coeff.val.toLinearMap

omit [DecidableEq F] in
theorem coeff_span : rowSpan F (coeffRows A a) = A.coeff.toSubmodule := by
  rw [coeffRows,row_span_map,rowSpan_basis,Submodule.map_top]
  exact Submodule.range_subtype A.coeff.toSubmodule

def kernelRows := (Fiber.rows (Coordinates.fromBasis d) (Coordinates.fromBasis (rowEndBasis v))
  R.D.val.toLinearMap (coeffRows A a)).map R.right.toLinearMap

theorem kernel_length : (R.kernelRows A v a d).length = k := by
  rw [kernelRows,List.length_map,Fiber.length]
  simp [Coordinates.fromBasis]

theorem kernel_span : rowSpan F (R.kernelRows A v a d) = (R.kernel A).toSubmodule := by
  rw [kernelRows,row_span_map,Fiber.span,coeff_span]
  ext z
  rw [Submodule.mem_map]
  exact (R.kernel_iff A z).symm

variable (rs : List M) {C : Subalgebra F M} (hs : rowSpan F rs = C.toSubmodule)

def historyRows := Fiber.slice (Coordinates.fromBasis b) LinearMap.id rs (R.kernelRows A v a d)

theorem history_length : (R.historyRows A v a d b rs).length = k := by
  rw [historyRows,Fiber.slice,kernelRows_length,R.kernel_length]

include hs in
theorem history_span :
    rowSpan F (R.historyRows A v a d b rs) = (R.kernel A ⊓ C).toSubmodule := by
  rw [historyRows,Fiber.slice_span,R.kernel_span,hs]
  rfl

end Regular

end GI.Auxiliary.Common
