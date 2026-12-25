module

public import GIReduce.LogSquared.Positions.TreePassiveScreen

@[expose] public section

/-!
# Existence of a total semantic comparison without off-schedule execution
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

open Batch Coupling Blocks.Phases GI.LogSquared.Coordinates
attribute [local instance] Blocks.Operators.tower Blocks.Operators.finiteOp
  Blocks.Operators.spaceFinite indexEq

variable (v : Instance p Y z)
local notation "marking" => named v.P.L v.q.incl
local notation "passive" => perm v.q.incl
local notation "tuple" => label v.q.incl
local notation "coherent" => labeled v.P.L v.q.incl v.q.injective
local notation "factored" => through v.P.L v.q.incl

attribute [local instance] Instance.eqGroup Instance.prime Instance.scalar
  Instance.finiteSpace Instance.vectors Instance.vecEq Instance.forms Instance.formEq Instance.fields
local notation "grp" => v.q.H
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "gens" => v.q.seeds.entries
local notation "genAll" => v.q.seeds.top
local notation "origin" => source marking (RightAction.toPerm passive) tuple coherent

variable (D : Setup v)

local notation "remainingWork" => Setup.front v D
local notation "gate" => Task marking passive z.t
local notation "terminalReply" => branchReply ctx lhsV rhsV (terminalGroup tuple)
local notation "lastReply" => reply marking passive ctx lhsV rhsV z.t
local notation "smaller" => Permitted (S := grp) (K := gate)
    (J := Work.Job remainingWork) Sigma.fst (Work.dim remainingWork)
    (D.U.e*D.U.n) v.P.u z.M
local notation "replies" => Blocks.Phases.Answer terminalReply
    (Blocks.Phases.Answer (Work.Reply remainingWork) lastReply)

variable (a : Endpoints v D)

def Endpoints.Extends (b : Boundary v) :=
  ∀ (go : D.Continue v) (i : Subtype (D.Admissible v)),
    D.handle v a go i = D.route v b go i.val

/-- Witnesses for requests outside the schedule are only used in a proof.
The actual restricted walk never asks for them. -/
theorem Endpoints.extension : ∃ b, a.Extends v D b := by
  let _ := Bases.eqField v D.U
  have ok := all_jobs marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect
  let b : Boundary v := {
    leaf := fun g => if h : v.active ≤ z.M then a.leaf h g
      else Classical.choice (ok (.inl g))
    gap := fun j =>
      letI := D.eqSub j.c
      if h : z.M < v.active ∧ j.sub.group = D.selected v j.c then a.gap h.1 j h.2
      else Classical.choice (ok (.inr (.inr j))) }
  refine ⟨b,?_⟩
  intro go i
  rcases i with ⟨⟨g | (k | j),h⟩,hi⟩
  · change v.active ≤ z.M at hi
    simp only [Setup.handle,Setup.route,b,dite_eq_left hi]
  · rfl
  · change z.M < v.active ∧ j.sub.group = D.selected v j.c at hi
    simp only [Setup.handle,Setup.route,b,dite_eq_left hi]

end Passive

end Mixed
end GI.LogSquared.Positions
end

