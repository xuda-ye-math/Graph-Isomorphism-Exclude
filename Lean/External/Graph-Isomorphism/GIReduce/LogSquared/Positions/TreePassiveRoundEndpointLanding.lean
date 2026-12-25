module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEndpointLabels

@[expose] public section

/-!
# Install image requests using the actual paired tables and a solvable radical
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

variable {Z : Type} [Fintype Z] [DecidableEq Z] {d : ℕ} {α : Type}
    {G X N : Type} [Group G] [DecidableEq G] [Group N] [DecidableEq N] [Group.IsSolvable N]
    [Fintype X] [DecidableEq X] (A : GI.Service.Domain G X) (E : GI.Service.Domain N Z)
    (f : G →* Paired.product D N) (j : Cyclic (ZMod p) G d α) (hd : descends j f)

def pairedEndpoint : Cyclic (ZMod p) (Full (fun i => (D i).position) Z) d α :=
  let _ : ∀ i, Fintype (D i).position := fun i => (D i).table
  labelledEndpoint j A E f hd

local notation "task₁" => pairedEndpoint P ι D A E f j hd
local notation "child₁" => pairedChild v q hq P ι hi D h main gap hs task₁

omit [Fintype (minima Q)] in
theorem pairedEndpoint_sol : Group.IsSolvable (perm (task₁).incl).toPerm.range := by
  let _ : ∀ i, Fintype (D i).position := fun i => (D i).table
  exact labelled_solvable j A E f hd

def endpointBases (U : JobBases j) : Bases child₁ where
  e := U.e
  m := U.m
  n := U.n
  field := U.field
  coeff := U.coeff
  space := U.space

variable {R : Encoding p}

def endpointLanding (U : JobBases j)
    (code : Small b (child₁).q.H → (child₁).Tuned → 0 < d → R child₁) :
    Landing R v (pairRate k) :=
  pairedLanding v q hq P ι hi D h main gap hs task₁ (pairedEndpoint_sol P ι D A E f j hd)
    (endpointBases v q hq P ι hi D h main gap hs A E f j hd U) code

end Passive

end Mixed
end GI.LogSquared.Positions
end

