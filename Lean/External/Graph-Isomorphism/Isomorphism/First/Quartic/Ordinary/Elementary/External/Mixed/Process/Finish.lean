module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Process.Grid
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Factoring the return into relaxation, restoration, and ordered compression
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Task

variable (a : Task)

abbrev restore (z : GeneratorCoset a.N.L) :=
  let := a.N.R.actualEq
  (a.N.restorePlan a.S.ht a.z.property z).run a.S.ops.linear

abbrev repaired := a.relaxed.bind a.restore

private theorem flattened :
    a.N.relaxed a.C (a.N.defaults a.C) (a.N.nextDefault a.C a.next) a.S.e = a.relaxed :=
  a.N.R.certified_run a.C.p a.N.D a.N.hc a.C.covers a.N.x a.N.y a.ordinary
    a.S.e a.N.a a.N.b

private theorem returned (z : Option (GeneratorCoset a.N.L))
    (hz : answers z = (a.N.family a.C).relaxed a.N.x a.N.y
      (a.N.R.corrections a.N.D a.S.e a.N.a a.N.b a.N.x) a.N.η) :
    (a.N.finish a.C a.S.ops a.S.ht a.z.property _ z hz).answer =
      a.N.R.shorten (z.bind a.restore) := by
  cases z <;> rfl

theorem result : a.plan.answer = a.N.R.shorten a.repaired := by
  have he : a.plan = a.N.updated a.C a.S.ops a.S.e a.next a.S.ht a.z.property :=
    CoverRule.execute.eq_1 _ _ _ _ _ _
  rw [he,Node.updated_eq,Node.step]
  refine (a.returned _ _).trans ?_
  rw [a.flattened]

abbrev width := a.N.degree + a.S.b

abbrev domain := a.N.R.domain.restrict a.N.η a.N.R.injective

def test : List a.N.L → a.N.L → Bool :=
  let := a.N.R.actualEq
  Sift.fastMember a.domain.action a.domain.points

theorem correct : MembershipSpec a.test := by
  let := a.N.R.actualEq
  exact Sift.fastMember_correct _ a.domain.injective _ a.domain.complete

theorem short_reply : a.reply =
    Pullback.reply a.act (BudgetTest.shorten a.test a.repaired) :=
  congrArg (Pullback.reply a.act) a.result

variable {α : Type} {Γ : Context α} {x : α → Task}

theorem shortened (hd : Num Γ (fun i => (x i).width))
    (h : Word Γ (fun i => Pullback.reply (x i).act (x i).repaired)) :
    Word Γ (fun i => (x i).reply) := by
  have hx := GI.RAM.QuarticProjection.Cyclic.shorten (fun i => (x i).act)
    (fun i => EqualizerRAM.actual_faithful (x i).N.R (x i).S.v)
    (fun i => (x i).test) (fun i => (x i).correct) _ hd h
  exact hx.congr fun i => (x i).short_reply.symm
end Task
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

