module

public import GIReduce.LogSquared.Positions.TreePassiveSetup

@[expose] public section

/-!
# Each request has a smaller panel and a genuine projected action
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

abbrev Setup.front :=
  letI := Bases.eqField v D.U
  commonRun marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect

def Setup.next (j : (D.front v).Job) : Instance p Y z :=
  letI := Bases.eqField v D.U
  ⟨v.P.without j.1,(D.front v).dim j,(D.front v).Reply j,
    child marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect j⟩

theorem Setup.subgroup (j : (D.front v).Job) :
    (perm (D.next v j).q.incl).toPerm.range ≤ (passive).toPerm.range := by
  let _ := Bases.eqField v D.U
  exact passive_range marking passive tuple v.domain gens genAll coherent ctx D.U.space
    v.P.u v.P.size lhsV rhsV z.M z.t factored v.P.w v.P.periods
    D.U.field D.U.coeff D.data D.meet D.intersect j

theorem Setup.points (j : (D.front v).Job) :
    (D.next v j).P.degree Y ≤ v.P.degree Y :=
  v.P.degree_le j.1 Y

theorem Setup.depth (j : (D.front v).Job) :
    (D.next v j).P.rank = depth v.P.u (Finset.univ \ j.1) z.M :=
  rest_depth j.1 v.P.u z.M

end Passive

end Mixed
end GI.LogSquared.Positions
end

