module

public import GIReduce.LogSquared.Positions.TreePassiveAccount

@[expose] public section

/-!
# A recursive computation returns its transporter and a universally priced trace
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

def Instance.Below (w : Instance p Y z) :=
  0 < w.d ∧ w.d ≤ v.d ∧ w.P.degree Y ≤ v.P.degree Y ∧
    (perm w.q.incl).toPerm.range ≤ (perm v.q.incl).toPerm.range

structure Execution where
  log : Journal (Event p Y z) v.Certificate
  visits : ∀ e ∈ log.events, v.Below e.atNode
  paid : ∀ m : Meter, m.total log.events ≤ m.factor z * v.budget m.base

variable (main : CFSG) (a : Boundary v)

abbrev Setup.Smaller :=
  ∀ j : (remainingWork).Job, (D.next v j).d ≤ v.d → (D.next v j).P.rank < v.P.rank →
    Execution (D.next v j)

theorem Setup.below (f : D.Smaller v) (hp : 0 < v.d) :
    ∀ e ∈ (D.execute v main a (fun j hd hr => (D.next v j).restore (f j hd hr).log)).events,
      v.Below e.atNode := by
  have hv : v.Below v := ⟨hp,le_rfl,le_rfl,le_rfl⟩
  rw [Setup.execute_events]
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact hv
  obtain ⟨⟨g | (j | l),hj⟩,_,hx⟩ := List.mem_flatMap.mp h
  · obtain rfl := List.mem_singleton.mp hx
    exact hv
  · have hd : (D.next v j).d ≤ v.d := hj.1.trans (D.U.size v).le
    obtain ⟨hp',hs,hm,hi⟩ := (f j hd hj.2).visits e hx
    exact ⟨hp',hs.trans hd,hm.trans (D.points v j),hi.trans (D.subgroup v j)⟩
  · obtain rfl := List.mem_singleton.mp hx
    exact hv

def Setup.combine (hp : 0 < v.d) (f : D.Smaller v) : Execution v where
  log := D.execute v main a (fun j hd hr => (D.next v j).restore (f j hd hr).log)
  visits := D.below v main a f hp
  paid m := D.cost v main a (fun j hd hr => (D.next v j).restore (f j hd hr).log) m (fun j hd hr => (f j hd hr).paid m)

end Passive

end Mixed
end GI.LogSquared.Positions
end

