module

public import Isomorphism.SingleExponential.Chief.Mixed.Grid
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# Factoring the return into relaxation, restoration, and ordered compression
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Job

variable (a : Job)

abbrev restore (z : GeneratorCoset a.N.L) :=
  let := a.N.R.actualEq
  (a.N.restorePlan a.A.W.positive (a.z.size.trans a.A.W.depth) z).run a.ops.linear

abbrev repaired := a.relaxed.bind a.restore

private theorem returned (z : Option (GeneratorCoset a.N.L))
    (hz : answers z = (a.N.family a.C).relaxed a.N.x a.N.y
      (a.N.R.corrections a.N.D a.B.e a.N.a a.N.b a.N.x) a.N.η) :
    (a.N.finish a.C a.ops a.A.W.positive (a.z.size.trans a.A.W.depth) _ z hz).answer =
      a.N.R.shorten (z.bind a.restore) := by
  cases z <;> rfl

theorem result : a.plan.answer = a.N.R.shorten a.repaired := by
  rw [a.plan_eq,a.z.solved,Vector.State.done]
  refine (a.returned _ _).trans ?_
  rw [a.relaxation_eq]

abbrev width := a.N.degree + a.B.b

abbrev domain := a.N.R.domain.restrict a.N.η a.N.R.injective

def test : List a.N.L → a.N.L → Bool :=
  let := a.N.R.actualEq
  Sift.fastMember a.domain.action a.domain.points

theorem correct : MembershipSpec a.test := by
  let := a.N.R.actualEq
  exact Sift.fastMember_correct _ a.domain.injective _ a.domain.complete

theorem short_reply : a.answer =
    Pullback.reply a.act (BudgetTest.shorten a.test a.repaired) :=
  congrArg (Pullback.reply a.act) a.result

variable {α : Type} {Γ : Context α} {x : α → Job}

theorem shortened (hd : Num Γ (fun i => (x i).width))
    (h : Word Γ (fun i => Pullback.reply (x i).act (x i).repaired)) :
    Word Γ (fun i => (x i).answer) := by
  have hx := GI.RAM.QuarticProjection.Cyclic.shorten (fun i => (x i).act)
    (fun i => EqualizerRAM.actual_faithful (x i).N.R (x i).B.v)
    (fun i => (x i).test) (fun i => (x i).correct) _ hd h
  exact hx.congr fun i => (x i).short_reply.symm
end Job
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential


