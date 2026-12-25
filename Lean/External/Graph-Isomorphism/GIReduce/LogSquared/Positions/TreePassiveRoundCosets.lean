module

public import GIReduce.LogSquared.Positions.TreePassiveRoundProject

@[expose] public section

/-!
# Recover a short complete coset for each translated comparison on the old subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}
variable {R : Encoding p} [Fintype Y] [DecidableEq Y]
open GI.Service GI.LogSquared.Coordinates
variable (v : Instance p Y z) (U : Bases v) (B : Subgroup v.q.H)
    (rs : List v.q.H) (hr : Covers B rs)
    {Q X : Type} [Group Q] [Group X] (π : B →* Q) (η : X →* Q) (he : Function.Surjective η)
attribute [local instance] Instance.eqGroup
local notation "ctx" => v.q.task
local notation "lhsV" => v.q.x
local notation "rhsV" => v.q.y
local notation "replyAt" => branchReply ctx lhsV rhsV B

def bridgeTask := (onKernel ctx B).pullback (back π η)

abbrev bridgeReply (g : v.q.H) :=
  Stack.Reply (mixedSet (bridgeTask v B π η).action v.q.C lhsV ((v.q.task.move g 1).symm rhsV))

def projectBranch (g : v.q.H) (a : bridgeReply v B π η g) : replyAt g :=
  projectBridge π η (v.domain.restrict B) he a

def outerSweep : Query (replyAt) v.Certificate :=
  letI := U.eqField v
  checked ctx U.coeff lhsV rhsV v.domain v.q.seeds.entries v.q.seeds.top U.field U.space
    (sweep ctx U.coeff lhsV rhsV B rs hr v.domain)

theorem outer_trace (f : ∀ g, replyAt g) :
    letI := U.eqField v
    (outerSweep v U B rs hr).requests f =
      if zeroTest U.space lhsV || zeroTest U.space rhsV then [] else rs := by
  rw [outerSweep,checked_requests,sweep_trace]

end Passive

end Mixed
end GI.LogSquared.Positions
end

