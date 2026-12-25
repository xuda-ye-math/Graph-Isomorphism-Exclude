module

public import GIReduce.LogSquared.Positions.TreePassiveFiltered

@[expose] public section

/-!
# Produce the priced execution with the restricted endpoint interface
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

variable (main : CFSG) (hp : 0 < v.d) (f : D.Smaller v)

def Setup.exactLog :=
  D.tight v a main (fun j hd hr => (D.next v j).restore (f j hd hr).log)

def Setup.exactRun : Execution v where
  log := D.exactLog v a main f
  visits := by
    obtain ⟨b,he⟩ := a.extension v D
    rw [Setup.exactLog,D.tight_eq v a main _ b he]
    exact D.below v main b f hp
  paid := by
    obtain ⟨b,he⟩ := a.extension v D
    rw [Setup.exactLog,D.tight_eq v a main _ b he]
    exact (D.combine v main b hp f).paid

omit [DecidableEq Y] in
theorem Execution.eq_log {x y : Execution v} (h : x.log = y.log) : x = y := by
  cases x
  cases y
  congr

theorem Setup.exactRun_eq (b : Boundary v) (he : a.Extends v D b) :
    D.exactRun v a main hp f = D.combine v main b hp f :=
  Execution.eq_log v (D.tight_eq v a main
    (fun j hd hr => (D.next v j).restore (f j hd hr).log) b he)

end Passive

end Mixed
end GI.LogSquared.Positions
end

