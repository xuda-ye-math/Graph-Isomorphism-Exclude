module

public import GIReduce.LogSquared.Positions.TreePassiveTariff

@[expose] public section

/-!
# Composition with any recursive implementation on smaller instances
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

variable (main : CFSG) (a : Boundary v) (go : D.Continue v)
variable (m : Meter)

def Setup.Paid :=
  ∀ j hd hr, m.total (go j hd hr).events ≤ m.factor z * (D.next v j).budget m.base

theorem Setup.routed_cost (h : D.Paid v go m) (j : D.Call v) :
    m.total (D.route v a go j).events ≤ D.tariff v m j.val := by
  rcases j with ⟨g | (k | l),hj⟩
  · exact (Nat.add_zero _).le
  · exact h k (hj.1.trans (D.U.size v).le) hj.2
  · exact (Nat.add_zero _).le

theorem Setup.cost (h : D.Paid v go m) :
    m.total (D.execute v main a go).events ≤ m.factor z * v.budget m.base := by
  rw [Setup.execute_events,Meter.total,List.map_cons,List.sum_cons]
  let g := fun j => (D.route v a go j).value
  refine (Nat.add_le_add le_rfl ?_).trans (D.charge_list v main m g)
  exact m.flat _ _ _ (D.routed_cost v a go m h)

end Passive

end Mixed
end GI.LogSquared.Positions
end

