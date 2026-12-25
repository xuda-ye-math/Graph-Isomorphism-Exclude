module

public import Isomorphism.LogSquared.LightRAM.Transversal
public import Isomorphism.SingleExponential.Auxiliary.Comparison

@[expose] public section

/-! # An exact ordered merge after restriction of scalars -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra

namespace RowCut
variable (b : RowCut)

abbrev family := b.x.N.A.batchFamily b.x.N.η b.roll b.x.N.D b.x.N.hc b.x.B.t b.x.C.covers
abbrev U := b.family.space b.x.N.x b.I
abbrev source := b.family.source b.x.N.x b.I
abbrev eligible := b.family.Eligible b.x.N.x b.I
abbrev perm := b.x.amb.comp b.eligible.subtype
abbrev E := b.x.N.R.corrections b.x.N.D b.x.B.e b.x.N.a b.x.N.b b.x.N.x b.I
abbrev rs := b.x.N.R.cyclic b.I b.x.N.D b.x.N.b b.x.N.x
abbrev ts (j : b.x.Index) := b.x.N.R.cyclic (b.roll.atRow j) b.x.N.D b.x.N.b b.x.N.y
theorem spans : rowSpan b.x.B.F b.rs = b.U :=
  (b.x.N.R.cyclic_spec b.I b.x.N.D b.x.N.b b.x.N.x).2.2

end RowCut

structure Comparison where
  b : RowCut
  j : b.x.Index
  z : b.x.N.A.ambient
  width : b.x.N.X → ℕ
  order : ∀ i, Nat.card (b.x.N.A.locals (b.x.N.A.color i)) ≤ 2 ^ width i
  aux : GI.Auxiliary.Solver.{0,0} b.x.B.F

namespace Comparison

variable (c : Comparison)

abbrev cap := Presentation.auxCap c.b.I c.width

abbrev slice : Slice :=
  ⟨c.b,c.cap,Presentation.auxCap_spec c.b.I c.width c.order,c.b.rs,c.b.ts c.j,c.z⟩

abbrev W := c.b.family.space c.b.x.N.y (c.b.roll.atRow c.j)

theorem spans : rowSpan c.b.x.B.F (c.b.ts c.j) = c.W :=
  (c.b.x.N.R.cyclic_spec _ c.b.x.N.D c.b.x.N.b c.b.x.N.y).2.2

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

local instance : Module (ZMod c.b.x.B.p) (Module.End c.b.x.B.F c.b.x.N.V) :=
  c.slice.endSpace
local instance : Algebra (ZMod c.b.x.B.p) c.b.x.N.C := c.slice.algebra
local instance : IsScalarTower (ZMod c.b.x.B.p) c.b.x.N.Cᵐᵒᵖ (Module.End c.b.x.B.F c.b.x.N.V) :=
  c.slice.scalars

set_option maxHeartbeats 1500000 in
abbrev run (r : c.b.M) : (c.slice.split.child r).Reply :=
  let q := c.solve (r.val*c.z)
  ⟨q.answer,q.sound.trans (c.slice.request r).job_solutions.symm,q.short⟩

theorem trace : c.plan.requests c.answer = c.slice.reps.map (fun r => r.val*c.z) :=
  c.b.x.N.D.auxiliary_tails _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem count : (c.plan.requests c.answer).length ≤ c.cap := by
  rw [c.trace,List.length_map]
  exact c.slice.count

set_option maxHeartbeats 2400000 in
theorem merge :
    let := c.b.x.N.A.ambientEq
    c.reply.answer = (c.slice.split.merge c.run).answer := by
  let := c.b.x.N.A.ambientEq
  unfold reply plan
  rw [GI.Position.Batches.Context.auxiliary_run]
  have he := GI.Position.Batches.Context.same_membership
    (c.b.x.N.R.batchTest_spec c.b.I) c.slice.full.job.q.member_spec
  rw [he]
  rfl

end Comparison

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
