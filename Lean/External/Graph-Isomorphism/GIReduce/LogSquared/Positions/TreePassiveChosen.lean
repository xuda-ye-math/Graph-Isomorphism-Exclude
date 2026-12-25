module

public import GIReduce.LogSquared.Positions.TreePassiveGapInput

@[expose] public section

/-!
# Recover the exact selected supplement at a successful residual call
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

variable (main : CFSG)
local notation "stage" => commonRun marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect
local notation "afterRows" => following marking passive tuple v.domain gens genAll coherent ctx
  D.U.space v.P.u v.P.size lhsV rhsV D.U.field D.U.coeff z.M z.t main D.pick

def Setup.selected (c : GeneratorCoset grp) :=
  letI := D.eqSub c
  let K := listGroup c.generators
  let r := Fintype.card (Points v.P.T Y)
  GI.Supplement.run (join ((marking).onGroup K.subtype)
    ((passive).comap K.subtype).toPerm.ker z.t) (D.pick c) r (2^(r^2))

def Setup.tailPlan :=
  letI := Bases.eqField v D.U
  letI := D.eqSub
  afterRows

theorem Setup.selected_tail (q) (g : ∀ j, lastReply j) :
    ∀ j ∈ ((D.tailPlan v main) q).requests g, j.sub.group = D.selected v j.c := by
  rcases q with ⟨_ | c,hw,hl⟩
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro j hj
    change j ∈ [_] at hj
    obtain rfl := List.mem_singleton.mp hj
    rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

