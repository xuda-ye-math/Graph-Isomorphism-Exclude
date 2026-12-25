module

public import GIReduce.LogSquared.Positions.TreePassiveDescendant

@[expose] public section

/-!
# The concrete node dialogue with a restricted recursive branch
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

abbrev Setup.Call := Subtype smaller
abbrev Setup.Response (j : D.Call v) := replies j.val

variable (main : CFSG)

def Setup.plan : Query (D.Response v) (Option (Corrected ctx lhsV rhsV)) :=
  letI := Bases.eqField v D.U
  letI := D.eqSub
  @guarded _ _ _ smaller (permittedDec _ _ _ _ _)
    (compareNode marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick)

theorem Setup.success (g : ∀ j, D.Response v j) : ((D.plan v main).run g).isSome := by
  let _ := Bases.eqField v D.U
  let _ := D.eqSub
  exact accepted marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick z.pos z.fits v.P.cap g

end Passive

end Mixed
end GI.LogSquared.Positions
end

