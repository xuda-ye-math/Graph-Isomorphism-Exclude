module

public import GIReduce.LogSquared.Positions.TreeDualImageDescent
public import GIReduce.LogSquared.Positions.TreeCutCornerChoices

@[expose] public section

/-!
# Uniform requests on the actual label image across finite scalar extensions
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

abbrev Packets (p : ℕ) [Fact p.Prime] (f : K →* L) {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) :=
  ∀ (E : Type) [Field E] [Finite E] [Algebra (ZMod p) E],
    ∀ q : Cut.Packet E f, Cut.Plan R fee (Cut.hit q) (Cut.packetSize q p)

variable (send : Packets p f R fee) (leaf : Cut.AffineBase (ZMod p) K R fee)

include hi in
def onSplit (A : ProjectiveRight F G V) {n : ℕ} (h : SplitAction A (f.comp ι) n)
    (X Y : Submodule F V) :
    Cut.Plan R fee (spaceSet A X Y) (Cut.charge (finrank (ZMod p) F) X) := by
  classical
  exact splitOrdinary f ι hi (Cut.coverOf A) h (Cut.finiteSplit F)
    (Cut.scalarFrom D (send F) (Cut.finiteSupply F K))
    (Cut.extendAffine (ZMod p) (Cut.finiteSplit _) leaf) X Y

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

