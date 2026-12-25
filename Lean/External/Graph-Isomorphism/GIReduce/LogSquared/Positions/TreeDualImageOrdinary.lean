module

public import GIReduce.LogSquared.Positions.TreeDualImageSimple

@[expose] public section

/-!
# Pay the cubic loss only once across both projection procedures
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
    {F V G : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Group G] [Finite G] (ι : G →* K) (hi : Function.Injective ι)
variable [Finite K] [CharP F p]
    (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)

omit [Fact p.Prime] [DecidableEq K] in
include lay in
theorem ImageLayer.mass_pos : 0 < M := by
  have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
  exact Nat.card_pos.trans_le lay.mass

include hi lay in
def ordinaryImage (A : ProjectiveRight F G V) (X Y : Submodule F V) :
    Cut.Plan R fee (spaceSet A X Y) (M^3 * Cut.charge (finrank (ZMod p) F) X) := by
  rw [Cut.charge,← Nat.mul_assoc]
  refine Cut.ordinary (Cut.coverOf A) (M^3 * finrank (ZMod p) F) ι hi
    (Cut.finiteSplit F) ?_ ?_ X Y
  · intro H W _ _ _ _ _ j hj T hs S U
    exact Cut.widen (simpleImage f δ lay D j hj send leaf (Cut.projective T) hs S U)
      (by rw [Cut.charge,Cut.charge,Nat.mul_assoc])
  · intro H W _ _ _ _ _ j hj E
    exact Cut.widen (Cut.extendAffine (ZMod p) (Cut.finiteSplit _) leaf j hj E)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (pow_pos
        (ImageLayer.mass_pos f δ lay) _)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

