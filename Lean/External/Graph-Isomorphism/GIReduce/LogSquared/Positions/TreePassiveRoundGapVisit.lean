module

public import GIReduce.LogSquared.Positions.TreePassiveRoundStart
public import GIReduce.LogSquared.Positions.TreePassiveAgrees
public import GIReduce.LogSquared.Positions.TreePassiveRecorded

@[expose] public section

/-!
# Recover the exact selected subgroup on every logged residual visit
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

variable (P : ∀ w : Instance p Y z, Task (named w.P.L w.q.incl) (perm w.q.incl) z.t → Prop)

def Event.validGap : Event p Y z → Prop
  | .residual w k => P w k
  | _ => True

theorem Setup.validGaps (main : CFSG) (a : Endpoints v D) (hp : 0 < v.d) (f : D.Smaller v)
    (here : ∀ k : gate, z.M < v.active → k.sub.group = D.selected v k.c → P v k)
    (below : ∀ j hd hr, ∀ e ∈ (f j hd hr).log.events, e.validGap P) :
    ∀ e ∈ (D.exactRun v a main hp f).log.events, e.validGap P := by
  obtain ⟨b,hb⟩ := a.extension v D
  rw [Setup.exactRun_eq _ _ _ _ _ _ _ hb]
  intro e he
  change e ∈ (D.execute v main b (fun j hd hr =>
    (D.next v j).restore (f j hd hr).log)).events at he
  rw [Setup.execute_events] at he
  rcases List.mem_cons.mp he with rfl | ht
  · exact True.intro
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp ht
  have hi := D.admitted_calls v main _ j hj
  rcases j with ⟨g | (j | l),hk⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact True.intro
  · exact below j (hk.1.trans (D.U.size v).le) hk.2 e hx
  · obtain rfl := List.mem_singleton.mp hx
    exact here l hi.1 hi.2

end Passive

end Mixed
end GI.LogSquared.Positions
end

