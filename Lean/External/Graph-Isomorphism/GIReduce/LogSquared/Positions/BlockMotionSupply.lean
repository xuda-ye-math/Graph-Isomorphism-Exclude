module

public import GIReduce.LogSquared.Positions.BlockMotionOrdered
public import GIReduce.LogSquared.Positions.TreePassiveRoundJointCount

@[expose] public section

/-!
# Discharge the coordinate service on every small-section panel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

open Passive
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
local notation "factored" => Passive.through v.P.L v.q.incl

attribute [local instance] Instance.eqGroup Instance.prime Instance.scalar
  Instance.finiteSpace Instance.vectors Instance.vecEq Instance.forms Instance.formEq Instance.fields
local notation "grp" => v.q.H
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "gens" => v.q.seeds.entries
local notation "genAll" => v.q.seeds.top
local notation "origin" => source marking (RightAction.toPerm passive) tuple coherent


def panel (U : Bases v) : PanelCoordinates v U := by
  letI := Bases.eqField v U
  intro B q i r
  exact Motion.ordered marking passive tuple v.domain gens genAll B coherent ctx U.space
    v.P.u v.P.size lhsV rhsV z.t Test.familyCap i factored U.field U.coeff q r

def supply (p : ℕ) [Fact p.Prime] : CoordinateWork p := by
  intro Y _ _ z w _
  exact panel w

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

