module

public import GIReduce.Auxiliary.Projection.Kernel
public import GIReduce.Vector.Execution.Products
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Compute a basis of the generated algebra

Product closure begins with the kernel rows and one corrected lift
per generator. Subsequent rounds need no further group operations.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side.Lifts

variable [DecidableEq F] {m n : ℕ}
  (a : Basis (Fin m) F A.coeff) (b : Basis (Fin n) F V)
  (rs : List V) {U : Submodule F V} (hr : rowSpan F rs = U)
variable [Finite (RowEnd F V)] (l : A.Lifts U)

def rows := Products.close (rowEndBasis b) (l.startRows a b rs)

include hr in
theorem rows_span : rowSpan F (l.rows a b rs) = (generated A.operators U).toSubmodule := by
  apply Products.correct
  · exact (l.start_le a b rs hr _).mpr l.contained
  · exact Submodule.mul_le.mpr fun _ hp _ hq => (generated A.operators U).mul_mem hp hq
  · intro D h hm
    have hh := (l.start_le a b rs hr D).mp h
    have ho : 1 ∈ D := hh (Or.inl (A.kernel U).one_mem)
    let R := D.toSubalgebra ho (fun _ _ hu hv => hm (Submodule.mul_mem_mul hu hv))
    exact l.generate_algebra (D := R) hh

def basis : IndexedBasis F (generated A.operators U) :=
  explicitBasis (rowEndBasis b) _ (l.rows a b rs) (l.rows_span a b rs hr)

theorem canonical : l.basis a b rs hr =
    standardBasis (rowEndBasis b) (generated A.operators U).toSubmodule :=
  explicitBasis_eq _ _ _ _

theorem length : (l.basis a b rs hr).1 ≤ n*n :=
  explicitBasis_length _ _ _ _

end Side.Lifts

end GI.Auxiliary.Projection
