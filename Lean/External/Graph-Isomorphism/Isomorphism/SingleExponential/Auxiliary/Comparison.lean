module

public import GIReduce.Vector.SingleExponential.Gather
public import Isomorphism.SingleExponential.Auxiliary.Transversal
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Route

@[expose] public section

/-!
# Agreement with the semantic vector branch

The solver is applied at the transported target of each particular tail.
The physical merger returns exactly the list order of the existing
vector branch, including when several successful generators coincide.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra

structure Comparison where
  b : Cut.Batch
  j : b.x.I
  z : b.x.N.A.ambient
  width : b.x.N.X → ℕ
  order : ∀ i, Nat.card (b.x.N.A.locals (b.x.N.A.color i)) ≤ 2 ^ width i
  aux : GI.Auxiliary.Solver.{0,0} (ZMod b.x.B.p)

namespace Comparison

variable (c : Comparison)

abbrev cap := Presentation.auxCap c.b.I c.width

abbrev slice : Slice :=
  ⟨c.b,c.cap,Presentation.auxCap_spec c.b.I c.width c.order,c.b.rs,c.b.ts c.j,c.z⟩

abbrev W := c.b.family.space c.b.x.N.y (c.b.roll.atRow c.j)

theorem spans : rowSpan (ZMod c.b.x.B.p) (c.b.ts c.j) = c.W :=
  (c.b.x.N.R.cyclic_spec _ c.b.x.N.D c.b.x.b c.b.x.N.y).2.2

abbrev task (g : c.b.x.N.A.ambient) : Task := { c.slice.request 1 with z := g }

theorem correct (g : c.b.x.N.A.ambient) :
    (c.task g).input.solutions = c.b.x.N.D.alignSet c.slice.H c.b.U c.W g := by
  rw [Task.correct,← c.b.spans,← c.spans]

abbrev solve (g : c.b.x.N.A.ambient) : (c.task g).input.Reply :=
  let := c.b.x.N.A.ambientEq
  c.aux (c.task g).input

def answer (g : c.b.x.N.A.ambient) : c.b.x.N.D.SpanReply c.slice.H c.b.U c.W g :=
  ⟨(c.solve g).answer,(c.solve g).sound.trans (c.correct g),(c.solve g).short⟩

abbrev plan := c.b.x.N.D.auxiliary c.b.M c.b.U c.W c.z c.slice.H
  (pure_le _ _) (c.b.x.N.R.batchTest _) (c.b.x.N.R.batchTest_spec _)
  c.slice.check c.slice.ok c.slice.ambient c.cap c.slice.top c.slice.index

abbrev reply := c.plan.run c.answer

abbrev run (r : c.b.M) : (c.slice.request r).input.Reply :=
  c.solve (r.val*c.z)

theorem trace : c.plan.requests c.answer = c.slice.reps.map (fun r => r.val*c.z) :=
  c.b.x.N.D.auxiliary_tails _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem count : (c.plan.requests c.answer).length ≤ c.cap := by
  rw [c.trace,List.length_map]
  exact c.slice.count

theorem merge :
    let := c.b.x.N.A.ambientEq
    c.reply.answer = (c.slice.split.merge c.run).answer := by
  let := c.b.x.N.A.ambientEq
  unfold reply plan
  rw [GI.Position.Batches.Context.auxiliary_run]
  have he := GI.Position.Batches.Context.same_membership
    (c.b.x.N.R.batchTest_spec c.b.I) c.slice.full.input.member_spec
  rw [he]
  rfl

end Comparison

end GI.RAM.Auxiliary.SingleExponential.Mixed
