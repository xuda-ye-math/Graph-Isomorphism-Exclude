module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEndpointLanding

@[expose] public section

/-!
# Factor the remaining task into cyclic endpoints on the original comparison group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree

local notation "newBudget" => nextLimits z k b (pairMass P ι D)
local notation "matrixData" => nextPanel v q hq P ι hi D h main gap hs

open GI.Service
variable [DecidableEq Y] {Z X N W : Type} [Fintype Z] [DecidableEq Z]
    [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    [Fintype X] [DecidableEq X]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
attribute [local instance] Instance.eqGroup

/-- An endpoint reduction acts entirely on the comparison group.
Only its scalar-kernel condition refers to the map to the new product. -/
structure FibrePlan where
  Job : Type
  dim : Job → ℕ
  value : Job → Type
  task : ∀ i, Cyclic (ZMod p) (bridge π η) (dim i) (value i)
  bases : ∀ i, JobBases (task i)
  scalar : ∀ i, descends (task i) (forward π η)
  plan : ∀ g : v.q.H, Query value (bridgeReply v B π η g)
  budget : ∀ r g, (((plan g).requests r).map dim).sum ≤ v.d

variable (A : Domain (bridge π η) X) (E : Domain N Z)
    (L : FibrePlan v P ι D B π η)
abbrev comparisonEq : DecidableEq (bridge π η) :=
  let _ : DecidableEq v.q.H := v.eqGroup
  let _ : DecidableEq (Paired.product D N) :=
    inferInstanceAs (DecidableEq ((∀ i, (D i).position) × N))
  inferInstanceAs (DecidableEq {x : B × Paired.product D N // x ∈ bridge π η})

attribute [local instance] comparisonEq

local notation "job₁" => pairedEndpoint P ι D A E (forward π η)
def fibreChild (i : L.Job) :=
  pairedChild v q hq P ι hi D h main gap hs (job₁ (L.task i) (L.scalar i))

variable {R : Encoding p}
    (code : ∀ i : L.Job,
      Small b (fibreChild v q hq P ι hi D h main gap hs B π η A E L i).q.H →
      (fibreChild v q hq P ι hi D h main gap hs B π η A E L i).Tuned →
      0 < L.dim i → R (fibreChild v q hq P ι hi D h main gap hs B π η A E L i))

def fibreLand (i : L.Job) : Landing R v (pairRate k) :=
  endpointLanding v q hq P ι hi D h main gap hs A E (forward π η) (L.task i)
    (L.scalar i) (L.bases i) (code i)

variable (U : Bases v) (rs : List v.q.H) (cover : Covers B rs) (onto : Surjective η)
local notation "land₁" => fibreLand v q hq P ι hi D h main gap hs B π η A E L code

def fibreSwitch : Switch R v (pairRate k) :=
  assembleChange v U B rs cover π η onto land₁ L.plan L.budget
    (Nat.clog 2 rs.length) (Nat.le_pow_clog (by decide) _)

theorem fibreSwitch_bound {m : ℕ} (limit : rs.length ≤ 2^m) :
    (fibreSwitch v q hq P ι hi D h main gap hs B π η A E L code U rs cover onto).bound ≤ m :=
  Nat.clog_le_of_le_pow limit

end Passive

end Mixed
end GI.LogSquared.Positions
end

