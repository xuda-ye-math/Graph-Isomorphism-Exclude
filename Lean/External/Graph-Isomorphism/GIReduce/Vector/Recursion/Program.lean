module

public import GIReduce.Vector.Weights.Local
public import GIReduce.Position.Budget.VectorCertified
public import GIReduce.Position.Batches.Mixed.Work
public import GIReduce.Position.Batches.Mixed.Registered

@[expose] public section

/-!
# One weighted step with certified questions

The relaxation is a dialogue restricted to well-formed vector
children. Restoration consumes only the resulting generator coset.
All bounds in this file are uniform in the choice of legal replies.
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
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

abbrev Input := Subtype (Allowed z.p z.N.D z.N.x)
abbrev Responses := Service z.p z.N.D z.N.hc z.roster.covers z.N.x z.N.y

def programme := certified z.N.R z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b
  z.N.x z.N.y (z.N.width W.e) z.widths.order

variable (f : z.Responses)

def trace := (z.programme e).requests f
def relaxation := (z.programme e).run f

theorem correct : answers (z.relaxation e f) =
    (z.N.family z.roster).relaxed z.N.x z.N.y (z.N.R.corrections z.N.D e z.N.a z.N.b z.N.x) z.N.η :=
  certified_exact z.N.R z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y
    (z.N.width W.e) z.widths.order f z.roster.active W.positive

theorem trace_branch :
    ((z.trace e f).filterMap (recursive z.p z.N.D z.N.x ∘ Subtype.val)).length ≤ z.branches :=
  certified_children z.N.R z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y
    (z.N.width W.e) z.widths.order f W.s z.row_threshold W.scale z.row_calls

theorem trace_all :
    (z.trace e f).length ≤ z.p.points.length^2*2^cellLog W+2^(20*z.N.degree+7) :=
  certified_count z.N.R z.p z.N.D z.N.hc z.roster.covers e z.N.a z.N.b z.N.x z.N.y
    (z.N.width W.e) z.widths.order f W.s z.row_threshold W.scale z.entry_cap

variable (ops : Operations.{u} P F)

abbrev localLog (W : Plan ι t) := workLog W.D W.s.d t (vectorConstant*W.s.r^4)

def localCost := (z.trace e f).length +
  z.N.finishing ops W.positive (z.size.trans W.depth) (z.relaxation e f)

theorem localCost_bound : z.localCost e f ops ≤ 2^localLog W :=
  work_estimate z.size z.all_subsets (z.trace_all e f)
    (z.N.finishing_count ops W.positive (z.size.trans W.depth) _)

def done [Finite F] : z.N.Result :=
  z.N.finish z.roster ops W.positive (z.size.trans W.depth)
    (z.N.R.corrections z.N.D e z.N.a z.N.b z.N.x) (z.relaxation e f) (z.correct e f)

end State
end GI.Position.Batches.Mixed.Vector
