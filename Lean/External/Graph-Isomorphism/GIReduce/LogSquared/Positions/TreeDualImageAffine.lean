module

public import GIReduce.LogSquared.Positions.TreeDualImagePrincipal

@[expose] public section

/-!
# Reduce the affine base to scalar packets and the local probes
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open GI.LogSquared.Classical.Natural
variable {K L B : Type} [Group K] [Group L] [Group B] (f : K →* L)
    (δ : K →* B) {p M : ℕ} [Fact p.Prime] (lay : ImageLayer f δ p M)
    {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    {P : Type} [Fintype P] [DecidableEq P] [DecidableEq K] (D : Domain K P)
    [Finite K] (send : Packets p f R fee)
    {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
open Cut
variable (l : List (Cut.Probe K)) (sol : Group.IsSolvable (Cut.joint l))

include lay sol in
def affineImage : Cut.AffineBase (ZMod p) K R fee := by
  intro H W _ _ _ _ _ i hi T h
  let z := Cut.presentFrom (Cut.finiteSupply (ZMod p) K) i hi T
  exact leafImage (Cut.job D i hi T z) h f δ lay D i hi send l sol

variable {C F V : Type} [Ring C] [Field F] [Algebra F C]
    [AddCommGroup V] [Module F V] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (A : Context F G V C) (x y : V)
    [FiniteDimensional F V] [Finite F] [Module.Finite F C] [Algebra (ZMod p) F]

include lay sol hj in
def kernelImage :
    Cut.Plan R fee (mixedSet A.action C x y)
      (M^3 * (finrank (ZMod p) F * finrank F V)) :=
  cyclicImage f δ lay D send (affineImage f δ lay D send l sol) j hj A x y

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

