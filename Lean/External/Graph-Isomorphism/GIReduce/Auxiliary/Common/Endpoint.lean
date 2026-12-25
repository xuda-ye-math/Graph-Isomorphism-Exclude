module

public import GIReduce.Auxiliary.Common.Origin
public import GITheory.Auxiliary.Common.Target
public import GITheory.Auxiliary.Common.Stop

@[expose] public section

/-!
# One side of an equation with histories

Store bases for the original matrices and for the common algebra.
A failed test produces a proper vector problem. A successful test
gives ordered lifts for the new history. Both outcomes use the
same saved labels at every step.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)

structure Endpoint (n t : ℕ) where
  support : R.Supports A
  vector : Basis (Fin n) F V
  common : Basis (Fin t) F M
  coeff : IndexedBasis F A.coeff
  source : IndexedBasis F R.D
  cross : IndexedBasis F R.E
  gens : List G
  full : listGroup gens = ⊤

namespace Endpoint

variable {R A} {n t : ℕ} (f : R.Endpoint A n t) [Finite M] [DecidableEq F]
    {C : Subalgebra F M} (rs : List M) (hr : rowSpan F rs = C.toSubmodule)

def rows (l : f.support.Lifts C) :=
  l.spanRows f.vector f.coeff.2 f.source.2 f.common rs

include hr in
theorem correct (l : f.support.Lifts C) :
    rowSpan F (f.rows rs l) = (f.support.span C).toSubmodule :=
  l.span_exact _ _ _ _ _ hr

theorem size (l : f.support.Lifts C) : (f.rows rs l).length ≤ t :=
  l.span_size _ _ _ _ _

variable [Finite (RowEnd F V)]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def inspect (u : Mˣ) {T : Set G} (h : T ⊆ R.history C u A) :
    Branch A R.x T n ⊕ f.support.Origin C u f.gens := by
  let := Module.Finite.of_basis f.cross.2
  let e := R.pullBasis f.cross.2 f.common f.vector rs hr
  let b := R.reader A C u f.support d f.vector f.coeff.2 e.2
  match f.support.update f.gens f.full b with
  | .proper hm =>
    rw [R.projected] at h hm
    exact .inl ⟨R.read u.val,R.pull C,e,R.size _ _ _ rs hr,
      f.support.cross.mono (Set.Subset.refl _) (R.pull_le C),hm,h⟩
  | .pass z => exact .inr z

end Endpoint

end Regular

end GI.Auxiliary.Common
