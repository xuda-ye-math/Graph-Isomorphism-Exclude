module

public import GIReduce.LogSquared.Positions.TreePassiveCalls

@[expose] public section

/-!
# Budget on the exact restricted call list in recursive input coordinates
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

def Instance.weight (c₀ : ℕ) := mass v.d c₀ (fun i => 2*v.P.w i) Finset.univ
def Instance.budget (c₀ : ℕ) := v.P.reserve v.d c₀

theorem Setup.details (main : CFSG) (g : ∀ j, D.Response v j) (c₀ : ℕ) :
    ∃ (ls : List grp) (cs : List (remainingWork).Job) (rs : List gate),
      ((D.plan v main).requests g).map Subtype.val =
        ls.map Sum.inl ++ cs.map (Sum.inr ∘ Sum.inl) ++ rs.map (Sum.inr ∘ Sum.inr) ∧
      ls.length ≤ 2^z.M ∧ rs.length ≤ 1 ∧
      v.weight c₀ + (cs.map (fun j => (D.next v j).budget c₀)).sum ≤ v.budget c₀ ∧
      ∀ j ∈ cs, ∑ i ∈ j.1, v.P.u i ≤ z.M + 4*z.t*z.a := by
  let _ := Bases.eqField v D.U
  let _ := D.eqSub
  obtain ⟨ls,cs,rs,hq,hl,hr,hs,hd⟩ := allowance marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect main D.pick z.pos z.fits v.P.cap g
    c₀ (fun i => 2*v.P.w i) (fun _ => le_rfl) (r := z.r) v.P.width v.P.count
  refine ⟨ls,cs,rs,hq,hl,hr,?_,fun j hj => (hd j hj).2.2⟩
  rw [D.U.size v] at hs
  exact hs

end Passive

end Mixed
end GI.LogSquared.Positions
end

