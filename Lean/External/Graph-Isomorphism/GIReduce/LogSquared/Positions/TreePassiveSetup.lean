module

public import GIReduce.LogSquared.Positions.TreePassiveAmbient

@[expose] public section

/-!
# Separate the row and group services from recursive cyclic comparisons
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

structure Setup where
  U : Bases v
  data : letI := Bases.eqField v U
         ∀ (B : Finset v.P.I)
          (q : Success ctx (corrected marking (passive).toPerm tuple coherent B ctx) lhsV rhsV)
          (i : Batch.Index marking B z.t Test.familyCap) (g : origin B ctx lhsV),
          orderedData marking passive tuple v.domain gens genAll B coherent ctx U.space
            v.P.u v.P.size lhsV rhsV z.t Test.familyCap i factored U.field U.coeff q g
  meet : ∀ (B : Finset v.P.I) (j : Pair (origin B ctx lhsV)), j.Reply
  intersect : ∀ j : Pair grp, j.Reply
  eqSub : ∀ c : GeneratorCoset grp, DecidableEq (Subgroup (listGroup c.generators))
  pick : ∀ c : GeneratorCoset grp, GI.Supplement.Chooser
    (join ((marking).onGroup (listGroup c.generators).subtype)
      ((passive).comap (listGroup c.generators).subtype).toPerm.ker z.t)

end Passive

end Mixed
end GI.LogSquared.Positions
end

