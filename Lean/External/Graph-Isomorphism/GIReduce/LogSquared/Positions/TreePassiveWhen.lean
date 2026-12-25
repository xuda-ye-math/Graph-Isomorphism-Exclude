module

public import GIReduce.LogSquared.Positions.TreePassiveTerminalInput

@[expose] public section

/-!
# A terminal request occurs only for an enumerated coset below the cutoff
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

local notation "choicesAt" => leafTails tuple gens v.P.u

def Setup.OnBranch : grp ⊕ (remainingWork).Job ⊕ gate → Prop
  | .inl g => v.active ≤ z.M ∧ g ∈ choicesAt
  | .inr _ => z.M < v.active

theorem Setup.when_issued (main : CFSG) (g : ∀ j, D.Response v j) :
    ∀ j ∈ (D.plan v main).requests g, D.OnBranch v j.val := by
  let _ := Bases.eqField v D.U
  let _ := D.eqSub
  obtain ⟨f,_,he,_⟩ := guarded_node marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick g z.pos z.fits v.P.cap
  intro j hj
  have hg := List.mem_map_of_mem (f := Subtype.val) hj
  rw [show ((D.plan v main).requests g).map Subtype.val = _ from he] at hg
  by_cases hm : v.active ≤ z.M
  · have hl := (compare_small marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick f hm).1
    rw [hl] at hg
    split at hg
    · exact False.elim (List.not_mem_nil hg)
    obtain ⟨s,hs,heq⟩ := List.mem_map.mp hg
    rw [← heq]
    exact ⟨hm,hs⟩
  · have hl := Nat.lt_of_not_ge hm
    rw [compare_large marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick f hl] at hg
    obtain ⟨s,hs,heq⟩ := List.mem_map.mp hg
    rw [← heq]
    exact hl

end Passive

end Mixed
end GI.LogSquared.Positions
end

