module

public import GIReduce.Vector.Recursion.Program
public import GIReduce.Auxiliary.Input

@[expose] public section

/-!
# Dispatch a span alignment to a pure permutation group

The auxiliary input contains a faithful action on the source batch
alone. Its generators come from the local kernel. The target list
has already been moved back by the tail of this particular query.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

open GI.FiniteAlgebra

variable (i j : z.p.Index) (g : z.N.A.ambient)

abbrev pureGroup := z.N.A.pure (z.p.atRow i)

def auxInput : Auxiliary.Input F (z.pureGroup i) (z.p.atRow i) z.N.V z.N.C where
  letters := z.N.R.listedDomain (z.p.atRow i)
  action := permutation z.N.A.action (z.p.atRow i)
  faithful := permutation_injective _ _ z.N.A.ambient.subtype_injective
  gens := z.N.R.auxiliaryGenerators (z.p.atRow i) (z.N.width W.e) z.widths.order
  top := z.N.R.auxiliaryGenerators_top (z.p.atRow i) (z.N.width W.e) z.widths.order
  D := z.N.D.pull (z.pureGroup i).subtype
  m := z.N.m
  n := z.N.n
  a := z.N.a
  b := z.N.b
  source := z.N.R.cyclic (z.p.atRow i) z.N.D z.N.b z.N.x
  target := (z.N.R.cyclic (z.p.atRow j) z.N.D z.N.b z.N.y).map
    (z.N.D.action.act g).symm.toLinearMap

theorem auxInput_exact :
    (z.auxInput i j g).solutions = z.N.D.alignSet (z.pureGroup i)
      (z.N.D.orbitSpan (z.N.A.complement (z.p.atRow i)) z.N.x)
      (z.N.D.orbitSpan (z.N.A.complement (z.p.atRow j)) z.N.y) g := by
  ext x
  change z.N.D.aligns (rowSpan F (z.N.R.cyclic (z.p.atRow i) z.N.D z.N.b z.N.x))
    (rowSpan F ((z.N.R.cyclic (z.p.atRow j) z.N.D z.N.b z.N.y).map
      (z.N.D.action.act g).symm.toLinearMap)) x.val ↔ z.N.D.aligns _ _ (x.val*g)
  rw [rowSpan_map,(z.N.R.cyclic_spec _ z.N.D z.N.b z.N.x).2.2,
    (z.N.R.cyclic_spec _ z.N.D z.N.b z.N.y).2.2]
  exact (z.N.D.tail_iff _ _ _ _).symm

def align (f : Auxiliary.Solver.{u,w} F) :
    z.N.D.SpanReply (z.pureGroup i)
      (z.N.D.orbitSpan (z.N.A.complement (z.p.atRow i)) z.N.x)
      (z.N.D.orbitSpan (z.N.A.complement (z.p.atRow j)) z.N.y) g :=
  let := z.N.A.ambientEq
  let r := f (z.auxInput i j g)
  ⟨r.answer,r.sound.trans (z.auxInput_exact i j g),r.short⟩

end State
end GI.Position.Batches.Mixed.Vector
