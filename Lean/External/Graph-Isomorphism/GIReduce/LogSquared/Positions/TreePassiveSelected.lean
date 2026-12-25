module

public import GIReduce.LogSquared.Positions.TreePassiveChosen

@[expose] public section

/-!
# A residual task in the dialogue comes from the prescribed normalizer descent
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

theorem Setup.selected_call (g : ∀ j, D.Response v j) (j : gate)
    (hj : Sum.inr (Sum.inr j) ∈ ((D.plan v main).requests g).map Subtype.val) :
    j.sub.group = D.selected v j.c := by
  obtain ⟨l,hl,he⟩ := List.mem_map.mp hj
  have hs := D.when_issued v main g l hl
  rw [he] at hs
  have ha : z.M < ∑ i, v.P.u i := hs
  let _ := Bases.eqField v D.U
  let _ := D.eqSub
  obtain ⟨f,_,hr,_⟩ := guarded_node marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick g z.pos z.fits v.P.cap
  rw [show ((D.plan v main).requests g).map Subtype.val = _ from hr,
    compare_large marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick f ha] at hj
  obtain ⟨b,hb,heq⟩ := List.mem_map.mp hj
  obtain rfl := Sum.inr.inj heq
  rw [(expanded_trace marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick (right f)).1] at hb
  split at hb
  · exact False.elim (List.not_mem_nil hb)
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨_,_,hc⟩ := List.mem_map.mp h
    contradiction
  obtain ⟨j',h',he'⟩ := List.mem_map.mp h
  obtain rfl := Sum.inr.inj he'
  exact D.selected_tail v main ((stage).plan.run (left (right f))) (right (right f)) _ h'

end Passive

end Mixed
end GI.LogSquared.Positions
end

