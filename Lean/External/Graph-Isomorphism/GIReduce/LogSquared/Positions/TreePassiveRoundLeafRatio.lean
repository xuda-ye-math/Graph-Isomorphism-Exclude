module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSummary

@[expose] public section

/-!
# Charge all ordinary terminal calls to the positive frame entries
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


def Event.leaves : Event p Y z → ℕ
  | .terminal _ _ => 1
  | _ => 0

def Event.entries : Event p Y z → ℕ
  | .enter _ => 1
  | _ => 0

def LeafRatio (l : List (Event p Y z)) :=
  (l.map Event.leaves).sum ≤ 2^z.M * (l.map Event.entries).sum

def Setup.leafIndicator : grp ⊕ (remainingWork).Job ⊕ gate → ℕ
  | .inl _ => 1
  | _ => 0

theorem Setup.terminals (main : CFSG) (f : ∀ j, D.Response v j) :
    ((((D.plan v main).requests f).map Subtype.val).map (D.leafIndicator v)).sum ≤ 2^z.M := by
  obtain ⟨ls,cs,rs,he,hl,_⟩ := D.details v main f 0
  rw [he]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,Setup.leafIndicator,
    List.map_const',List.sum_replicate,smul_eq_mul,mul_one,mul_zero,add_zero]
  exact hl

omit [Fintype Y] [DecidableEq Y] in
private theorem flat_ratio {I : Type} (l : List I) (a : I → List (Event p Y z))
    (c : I → ℕ) (h : ∀ i, ((a i).map Event.leaves).sum ≤ c i + 2^z.M *
      ((a i).map Event.entries).sum) :
    ((l.flatMap a).map Event.leaves).sum ≤ (l.map c).sum +
      2^z.M * ((l.flatMap a).map Event.entries).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      Nat.mul_add]
    exact (Nat.add_le_add (h i) ih).trans_eq (add_add_add_comm _ _ _ _)

theorem Setup.leaf_ratio (main : CFSG) (a : Boundary v) (go : D.Continue v)
    (h : ∀ i hd hr, LeafRatio (go i hd hr).events) :
    LeafRatio (D.execute v main a go).events := by
  let f := D.route v a go
  let l := (D.plan v main).requests (fun j => (f j).value)
  have hc : (l.map (D.leafIndicator v ∘ Subtype.val)).sum ≤ 2^z.M :=
    (List.map_map ▸ D.terminals v main (fun j => (f j).value))
  have hr := flat_ratio l (fun j => (f j).events) (D.leafIndicator v ∘ Subtype.val) (by
    rintro ⟨g | (i | u),hj⟩
    · exact Nat.le_add_right 1 _
    · simp only [Function.comp_apply,Setup.leafIndicator,zero_add]
      exact h i (hj.1.trans (D.U.size v).le) hj.2
    · exact Nat.zero_le _)
  rw [Setup.execute_events]
  simp only [LeafRatio,List.map_cons,List.sum_cons,Event.leaves,Event.entries,zero_add,mul_add,mul_one]
  exact hr.trans (Nat.add_le_add_right hc _)

end Passive

end Mixed
end GI.LogSquared.Positions
end

