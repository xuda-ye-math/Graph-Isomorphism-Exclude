module

public import GIReduce.LogSquared.Positions.TreeCutCornerLeading
public import GIReduce.LogSquared.Positions.TreePassiveRoundBridgeDomain

@[expose] public section

/-!
# A faithful comparison domain on the two original lists and the paired positions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Passive.Gap (named v.P.L v.q.incl) ⊤ z.t)
variable (hs : Small b v.q.H)
open FrameTree


open GI.Service
variable [DecidableEq Y] {Z N W : Type} [Fintype Z] [DecidableEq Z]
    [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
attribute [local instance] Instance.eqGroup

variable (E : Domain N Z)

abbrev pairedPoints (Z : Type) := Points v.P.T Y ⊕ Points (fun i => ↥(D i).position) Z

def pairedDomain : Domain (bridge π η) (pairedPoints v P ι D Z) := by
  letI : ∀ i, Fintype (D i).position := fun i => (D i).table
  exact bridgeDomain π η (v.domain.restrict B)
    (newDomain E (fun i => ↥(D i).position))

variable (hp : IsPGroup p (forward π η).ker)

def pairedFibre : FibrePlan v P ι D B π η := by
  letI : ∀ i, Fintype (D i).position := fun i => (D i).table
  classical
  exact primaryFibre v P ι D B π η (pairedDomain v P ι D B π η E)
    (hp.of_equiv (forward_kernel π η))

end Cut

end Mixed
end GI.LogSquared.Positions
end

