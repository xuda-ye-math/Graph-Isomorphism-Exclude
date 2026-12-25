module

public import GIReduce.LogSquared.Positions.TreePassiveSupplement

@[expose] public section

/-!
# Generator input for each reached strict-gap comparison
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


abbrev Setup.Routines :=
  ∀ c : GeneratorCoset grp, Normalizers.Routine
    (join ((marking).onGroup (listGroup c.generators).subtype)
      ((passive).comap (listGroup c.generators).subtype).toPerm.ker z.t) (D.pick c)

variable (R : D.Routines v)

def Setup.supplement (c : GeneratorCoset grp) : Seeds (D.selected v c) :=
  letI := D.eqSub c
  Normalizers.seeds (v.domain.restrict (listGroup c.generators)) _ (D.pick c) (R c)
    (fullList _ _ (show listGroup c.generators = listGroup c.generators from rfl))
    (fullList_eq _ _ _)

def Setup.forTask (j : gate) (h : j.sub.group = D.selected v j.c) : Seeds j.sub.group :=
  h.symm ▸ D.supplement v R j.c

variable (main : CFSG) (g : ∀ i, D.Response v i) (j : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t)
    (hj : Sum.inr (Sum.inr j) ∈ ((D.plan v main).requests g).map Subtype.val)

include hj in
def Setup.reachedInput : Instance p Y z :=
  v.residualInput j (D.forTask v R j (D.selected_call v main g j hj))

include hj in
theorem Setup.reached_gap :
    let w := D.reachedInput v R main g j hj
    Gap (named w.P.L w.q.incl) (perm w.q.incl).toPerm.ker z.t :=
  v.residual_gap j

end Passive

end Mixed
end GI.LogSquared.Positions
end

