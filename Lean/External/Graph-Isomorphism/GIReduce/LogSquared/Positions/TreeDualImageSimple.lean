module

public import GIReduce.LogSquared.Positions.TreeDualImageFields

@[expose] public section

/-!
# Discharge every extended comparison by the split recursion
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

include hi lay in
def simpleImage (A : ProjectiveRight F G V)
    (hs : InnerIrreducible A (MonoidHom.id G)) (X Y : Submodule F V) :
    Cut.Plan R fee (spaceSet A X Y) (M^3 * Cut.charge (finrank (ZMod p) F) X) := by
  classical
  let a := Cut.shortSeeds (f.comp ι).ker
  let b := Cut.shortSeeds G
  refine irreduciblePlan (f.comp ι) (δ.comp ι) A (lay.restrict ι hi) hs
    (Module.finBasis F V) a.entries a.top b.entries b.top (Cut.faithfulDomain ι hi D)
    X Y (ZMod p) ?_
  intro E _ _ _ _ _ _ h t
  let J := commutingPart (f.comp ι) (δ.comp ι) A (lay.restrict ι hi)
    (primary_projective (δ.comp ι) A (lay.restrict ι hi).primary hs)
  exact onSplit f D (ι.comp J.subtype) (hi.comp J.subtype_injective)
    send leaf ((extendAction A E).comap J.subtype) h (X.baseChange E)
      ((A.subspaces.act Y t⁻¹).baseChange E)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

