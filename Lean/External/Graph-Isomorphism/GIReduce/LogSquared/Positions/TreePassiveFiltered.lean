module

public import GIReduce.LogSquared.Positions.TreePassiveExtend

@[expose] public section

/-!
# The restricted walk supplies exactly the same coset, trace and fees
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
variable (main : CFSG) (go : D.Continue v)

def Setup.filtered : Journal (Event p Y z) (Option v.Certificate) :=
  let q := walk (D.handle v a go)
    (@guarded _ _ _ (D.Admissible v) (D.checkable v) (D.plan v main))
  ⟨q.value.join,.enter v :: q.events,q.fee⟩

theorem Setup.agrees (b : Boundary v) (he : a.Extends v D b) :
    D.filtered v a main go = (D.execute v main b go).wrap := by
  have h := @walk_guard _ _ _ _ (D.Admissible v) (D.checkable v)
    (D.route v b go) (D.handle v a go) (D.plan v main) (D.admitted_calls v main _) (he go)
  unfold Setup.filtered
  rw [h]
  simp only [Journal.wrap,Setup.execute,Option.join_some,Option.some_get]

theorem Setup.filtered_success : (D.filtered v a main go).value.isSome := by
  obtain ⟨b,he⟩ := a.extension v D
  rw [D.agrees v a main go b he]
  rfl

def Setup.tight : Journal (Event p Y z) v.Certificate :=
  let q := D.filtered v a main go
  ⟨q.value.get (D.filtered_success v a main go),q.events,q.fee⟩

theorem Setup.tight_eq (b : Boundary v) (he : a.Extends v D b) :
    D.tight v a main go = D.execute v main b go := by
  unfold Setup.tight
  generalize_proofs hp
  revert hp
  rw [D.agrees v a main go b he]
  intro hp
  rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

