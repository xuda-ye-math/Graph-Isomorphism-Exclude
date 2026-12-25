module

public import GIReduce.LogSquared.Positions.TreePassiveWhen

@[expose] public section

/-!
# Carry the branch test through all nested traces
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

def Event.OnBranch : Event p Y z → Prop
  | .enter _ => True
  | .terminal w g => w.active ≤ z.M ∧
      g ∈ leafTails (label w.q.incl) w.q.seeds.entries w.P.u
  | .residual w _ => z.M < w.active

def Execution.OnBranch (x : Execution v) := ∀ e ∈ x.log.events, e.OnBranch

theorem Setup.on_branch (main : CFSG) (a : Boundary v) (hp : 0 < v.d) (f : D.Smaller v)
    (h : ∀ j hd hr, (f j hd hr).OnBranch (D.next v j)) :
    (D.combine v main a hp f).OnBranch v := by
  intro e he
  change e ∈ (D.execute v main a (fun j hd hr =>
    (D.next v j).restore (f j hd hr).log)).events at he
  rw [Setup.execute_events] at he
  rcases List.mem_cons.mp he with rfl | ht
  · exact True.intro
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp ht
  have hi := D.when_issued v main _ j hj
  rcases j with ⟨g | (j | l),hk⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact hi
  · exact h j (hk.1.trans (D.U.size v).le) hk.2 e hx
  · obtain rfl := List.mem_singleton.mp hx
    exact hi

end Passive

end Mixed
end GI.LogSquared.Positions
end

