module

public import GIReduce.LogSquared.Positions.TreeCutStep

@[expose] public section

/-!
# Ordinary comparisons by induction on the ambient dimension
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

variable [Finite G] [FiniteDimensional F V] {Q : Type} {R : Q → Type} {fee : Q → ℕ}
    (e : ℕ)

variable {K : Type} [Group K] (ι : G →* K) (hi : Function.Injective ι)
open GI.LogSquared.Classical.Natural

abbrev Simple (F K : Type) [Field F] [Group K] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (e : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j →
    ∀ (T : Blocks.Sections.Cover F F H W),
    InnerIrreducible (projective T) (MonoidHom.id H) →
    ∀ A D, Plan R fee (labels T A D) (charge e A)

structure Proper (U : Blocks.Sections.Cover F F G V) where
  space : Submodule F V
  stable : U.Stable space
  nonzero : space ≠ ⊥
  proper : space ≠ ⊤

abbrev Splitter (F : Type) [Field F] :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ T : Blocks.Sections.Cover F F H W,
      (PLift (InnerIrreducible (projective T) (MonoidHom.id H))) ⊕ Proper T

variable (splitter : Splitter F) (simple : Simple F K R fee e) (aff : Affine F K R fee e)

def below (splitter : Splitter F) (simple : Simple F K R fee e) (aff : Affine F K R fee e) (n : ℕ) : Smaller F K R fee e n := by
  induction n with
  | zero =>
    intro H W _ _ _ _ _ j hj lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro H W _ _ _ _ _ j hj lt T A D
    cases splitter T with
    | inl h => exact simple j hj T h.down A D
    | inr b =>
      refine step T b.stable e j hj b.nonzero b.proper A D ?_ aff
      intro L Z _ _ _ _ _ i hi less
      exact ih i hi (lt_of_lt_of_le less (Nat.le_of_lt_succ lt))

def ordinary (X Y : Submodule F V) : Plan R fee (labels U X Y) (charge e X) :=
  below e splitter simple aff (finrank F V + 1) ι hi (Nat.lt_succ_self _) U X Y

end Cut

end Mixed
end GI.LogSquared.Positions
end

