module

public import GIReduce.LogSquared.Positions.TreeDualImageOrdinary
public import GIReduce.LogSquared.Positions.TreeCutStripSweep

@[expose] public section

/-!
# Handle both kinds of matrix block at one common rate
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
    [Finite K] (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)
    {G : Type} [Group G] [Finite G] (j : G →* K) (hj : Function.Injective j)
open Cut
variable {F V W Z : Type} [Field F] [Finite F] [Algebra (ZMod p) F] [CharP F p]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    (A : Strip F G V W) (v : G → (Z →ₗ[F] V))
    (a : G → (End F Z)ˣ) (d : G → (W →ₗ[F] Z))
    (ho : RawLaws A v a d) (m n : Arrays F Z W V)

include lay hj ho in
def arrayImage :
    Cut.Plan R fee (rawLabels A v a d m n)
      (M^3 * (finrank (ZMod p) F * finrank F ((Z × W) →ₗ[F] V))) := by
  classical
  rw [← Nat.mul_assoc]
  refine Cut.rename (blockPlan (normalizedStrip A v a d) (normalizedHead v a)
    (normalized_laws A v a d ho) m n j hj (Module.finBasis F (Z →ₗ[F] V))
    (Cut.shortSeeds G) ?_ ?_) (raw_labels A v a d m n).symm
  · exact Cut.widen (ordinaryImage f δ lay D j hj send leaf A.left m.1.range n.1.range)
      (by rw [Cut.charge,Cut.charge,Nat.mul_assoc])
  · intro H T _ _ _ _ _ i hi E
    exact Cut.widen (Cut.extendAffine (ZMod p) (Cut.finiteSplit _) leaf i hi E)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (pow_pos
        (ImageLayer.mass_pos f δ lay) _)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

