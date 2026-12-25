module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPanelState

@[expose] public section

/-!
# Rebuild the recursive state on the actual smaller panel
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

local notation "childPanel" => nextPanel v q hq P ι hi D h main gap hs
local notation "childLimits" => nextLimits z k b (pairMass P ι D)
variable (S : PanelState p b v.P)

def afterPair : PanelState p b childPanel where
  prime := fun (i : I) => (D i).model.characteristic
  axes := paired_small v q hq P ι D hs
  window := S.window.next k (pairMass P ι D)
  radius := radiusRate * S.radius
  fits := by
    change nextRadius z.r ≤ radiusRate * S.radius * z.t ^ 8
    rw [Nat.mul_assoc]
    exact (radius_bounds S.window.positive).2.trans (Nat.mul_le_mul_left _ S.fits)
  cutoff := le_max_right _ _

variable [DecidableEq Y] {Z N W : Type} [Fintype Z] [DecidableEq Z]
    [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
    (E : GI.Service.Domain N Z) (hp : IsPGroup p (forward π η).ker)

def pairedCodes : Cut.PrimaryCodes v q hq P ι hi D h main gap hs B π η E hp
    (panelEncoding p b) :=
  fun _ _ _ _ => afterPair v q hq P ι hi D h main gap hs S

end Passive

end Mixed
end GI.LogSquared.Positions
end

