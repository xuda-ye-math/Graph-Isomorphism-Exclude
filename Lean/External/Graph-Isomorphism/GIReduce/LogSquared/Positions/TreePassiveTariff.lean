module

public import GIReduce.LogSquared.Positions.TreePassiveMeter

@[expose] public section

/-!
# Pay for boundary calls at the node and pass the same rates to its children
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

def Setup.tariff : grp ⊕ (remainingWork).Job ⊕ gate → ℕ
  | .inl _ => m.leaf * v.weight m.base
  | .inr (.inl j) => m.factor z * (D.next v j).budget m.base
  | .inr (.inr _) => m.gap * v.weight m.base

theorem Setup.charge_list (g : ∀ j, D.Response v j) :
    m.enter * v.weight m.base +
      (((D.plan v main).requests g).map (D.tariff v m ∘ Subtype.val)).sum ≤
        m.factor z * v.budget m.base := by
  obtain ⟨ls,cs,rs,he,hl,hr,hs,_⟩ := D.details v main g m.base
  rw [← List.map_map,he]
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,Setup.tariff]
  rw [repeated,repeated,List.sum_map_mul_left]
  refine le_trans ?_ (Nat.mul_le_mul_left (m.factor z) hs)
  rw [Nat.mul_add]
  have h₁ := Nat.mul_le_mul_right (m.leaf * v.weight m.base) hl
  have h₂ := Nat.mul_le_mul_right (m.gap * v.weight m.base) hr
  refine (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add h₁ le_rfl) h₂)).trans_eq ?_
  unfold Meter.factor
  ring

end Passive

end Mixed
end GI.LogSquared.Positions
end

