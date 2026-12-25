module

public import GIReduce.Position.Batches.Canonical
public import GIReduce.Position.Batches.Mixed.Node

@[expose] public section

/-!
# Descending along a certified vector edge

The vector basis is computed by the cyclic span algorithm. The
coefficient basis may be supplied by the caller, for example from
the list of generators defining the test algebra. Any basis gives
the same solution predicate. The semantic default uses the canonical
basis computed from any spanning generators of the given test.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest

universe u
variable {G P : Type} {ι F : Type*} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
  (N : Node.{u} G ι P F t) (p : N.Rows) (i : p.Index) (q : N.Vector p i)

abbrev Coefficients := Σ m, Basis (Fin m) F q.B

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]

def spaceBasis :=
  rowsBasis _ (N.R.cyclic_spec (p.atRow i) N.D N.b N.x).2.2
    (N.R.cyclic_spec (p.atRow i) N.D N.b N.x).2.1

def defaultCoefficients : N.Coefficients p i q :=
  standardBasis (rowEndBasis (N.spaceBasis p i)) q.B.toSubmodule

variable [Finite G] (h : N.Valid p i q) (a : N.Coefficients p i q)

def child : Node.{u} G ι P F t where
  X := N.A.kept (p.atRow i)
  A := N.A.shrink (p.atRow i)
  L := N.A.retainedGroup N.η p i
  η := N.A.childMap N.η p i
  R := N.R.child p i
  V := N.D.orbitSpan (N.A.complement (p.atRow i)) N.x
  C := q.B
  D := smaller p N.D N.x i q
  hc := h
  x := q.source
  y := q.target
  n := (N.R.cyclic (p.atRow i) N.D N.b N.x).length
  m := a.1
  b := N.spaceBasis p i
  a := a.2

theorem child_removed : (N.child p i q h a).degree + (p.atRow i).card ≤ N.degree :=
  N.A.removed _

theorem child_size :
    (N.child p i q h a).n ≤ N.n ∧
    (N.child p i q h a).m ≤ (N.child p i q h a).n * (N.child p i q h a).n := by
  refine ⟨(N.R.cyclic_spec (p.atRow i) N.D N.b N.x).1,?_⟩
  let b := rowEndBasis (N.spaceBasis p i)
  let := Module.Finite.of_basis b
  have he := q.B.toSubmodule.finrank_le
  have hf : finrank F q.B = a.1 := by rw [finrank_eq_card_basis a.2,Fintype.card_fin]
  rw [finrank_eq_card_basis b,Fintype.card_fin] at he
  exact hf.ge.trans he

def returnChild (r : (N.child p i q h a).Result) : Child.Over (N.A.projection N.η p i) q where
  answer := r.answer
  sound := r.sound.trans (smaller_exact p N.D N.x i q)
  short := r.short

end GI.Position.Batches.Mixed.Node
