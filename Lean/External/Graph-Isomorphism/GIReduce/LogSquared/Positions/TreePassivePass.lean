module

public import GIReduce.LogSquared.Positions.TreePassiveRouting

@[expose] public section

/-!
# Execute a complete stage and recover the correcting unit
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

abbrev Instance.Certificate := Corrected ctx lhsV rhsV

def Setup.execute : Journal (Event p Y z) v.Certificate :=
  let b := walk (D.route v a go) (D.plan v main)
  ⟨b.value.get (by rw [show b.value = _ from walk_value _ _]; exact D.success v main _),
    .enter v :: b.events,b.fee⟩

def Instance.restore (r : Journal (Event p Y z) v.Certificate) : Journal (Event p Y z) v.Output :=
  ⟨v.q.restore r.value.result,r.events,r.fee⟩

theorem Setup.execute_events :
    (D.execute v main a go).events =
      .enter v :: ((D.plan v main).requests (fun j => (D.route v a go j).value)).flatMap
        (fun j => (D.route v a go j).events) :=
  congrArg (Event.enter v :: ·) (walk_events _ _)

theorem Setup.execute_fee :
    (D.execute v main a go).fee =
      (D.plan v main).localCost (fun j => (D.route v a go j).value) +
        (((D.plan v main).requests (fun j => (D.route v a go j).value)).map
          (fun j => (D.route v a go j).fee)).sum :=
  walk_fee (D.route v a go) (D.plan v main)

end Passive

end Mixed
end GI.LogSquared.Positions
end

