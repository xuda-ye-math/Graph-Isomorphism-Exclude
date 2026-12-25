module

public import GIReduce.LogSquared.Positions.TreePassiveSolvableWork

@[expose] public section

/-!
# Final active enumeration followed by solvable kernel comparisons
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

local notation "kernelAt" => terminalGroup tuple
local notation "leafAt" => branchReply ctx lhsV rhsV kernelAt
variable (E : Envelope Y) (hv : E.Allows v)

variable [Group.IsSolvable E.image] (U : Bases v)

def Instance.lastReply (g : grp) : leafAt g :=
  let q := v.terminalInput E hv g
  q.restore (q.solvableLeaf U.field U.space U.coeff)

def Instance.lastWork (g : grp) :=
  (v.terminalInput E hv g).leafWork U.field U.space U.coeff

def Instance.lastSweep : Query (leafAt) v.Certificate :=
  letI := U.eqField v
  terminal tuple v.domain gens genAll v.P.u v.P.size ctx U.coeff lhsV rhsV U.field U.space

def Instance.finish : v.Certificate :=
  (v.lastSweep U).run (v.lastReply E hv U)

def Instance.lastCalls :=
  (v.lastSweep U).requests (v.lastReply E hv U)

theorem Instance.lastCount : (v.lastCalls E hv U).length ≤ 2^v.active := by
  let _ := U.eqField v
  exact terminal_count tuple v.domain gens genAll v.P.u v.P.size ctx U.coeff lhsV rhsV
    U.field U.space le_rfl _

theorem Instance.lastTotal :
    ((v.lastCalls E hv U).map (v.lastWork E hv U)).sum ≤ 2^v.active * leafBound v.d := by
  refine (List.sum_le_length_nsmul _ (leafBound v.d) ?_).trans ?_
  · intro x hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact (v.terminalInput E hv g).leafWork_le U.field U.space U.coeff
  rw [smul_eq_mul,List.length_map]
  exact Nat.mul_le_mul_right _ (v.lastCount E hv U)

end Passive

end Mixed
end GI.LogSquared.Positions
end

