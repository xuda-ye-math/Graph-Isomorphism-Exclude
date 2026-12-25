module

public import GIReduce.LogSquared.Positions.TreeCutAlgebra

@[expose] public section

/-!
# The primary kernel at the endpoints of the ordinary recursion
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (U : Blocks.Sections.Cover F F G V) {B X Y : Submodule F V} (hb : U.Stable B)

open GI.LogSquared.Classical.Natural
variable {K L : Type} [Group K] [Group L] (f : K →* L)
    {p : ℕ} [Fact p.Prime] (hp : IsPGroup p f.ker)

omit [Fact p.Prime] in
include hp in
theorem restricted_primary (ι : G →* K) (hi : Function.Injective ι) :
    IsPGroup p (f.comp ι).ker := by
  apply (hp.comap_of_injective ι hi).to_le
  intro x hx
  exact hx

variable [Finite G] [Finite F] [CharP F p] [FiniteDimensional F V]
    (ι : G →* K) (hi : Function.Injective ι)

include hp hi in
theorem simple_scalar (hs : InnerIrreducible (projective U) (MonoidHom.id G)) :
    ∀ g ∈ (f.comp ι).ker, ∃ c : Fˣ, ∀ x, U.act g x = (c : F) • x :=
  Passive.primary_projective (f.comp ι) (projective U) (restricted_primary f hp ι hi) hs

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ} {e : ℕ}

abbrev Scalar (F : Type) [Field F] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (e : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j →
    ∀ (T : Blocks.Sections.Cover F F H W),
    InnerIrreducible (projective T) (MonoidHom.id H) →
    (∀ g ∈ (f.comp j).ker, ∃ c : Fˣ, ∀ x, T.act g x = (c : F) • x) →
    ∀ A D, Plan R fee (labels T A D) (charge e A)

def primary (hp : IsPGroup p f.ker) (ι : G →* K) (hi : Function.Injective ι)
    (splitter : Splitter F) (scalar : Scalar f F R fee e) (aff : Affine F K R fee e)
    (X Y : Submodule F V) : Plan R fee (labels U X Y) (charge e X) := by
  refine ordinary U e ι hi splitter ?_ aff X Y
  intro H W _ _ _ _ _ j hj T hs
  exact scalar j hj T hs (simple_scalar T f hp j hj hs)

end Cut

end Mixed
end GI.LogSquared.Positions
end

