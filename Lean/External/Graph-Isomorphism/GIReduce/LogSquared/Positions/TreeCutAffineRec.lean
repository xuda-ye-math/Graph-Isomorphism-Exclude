module

public import GIReduce.LogSquared.Positions.TreeCutCocycleTail

@[expose] public section

/-!
# Affine descent with a dimension bound on every transcript
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

variable {Q : Type} {R : Q → Type} {fee : Q → ℕ} {K : Type} [Group K]

abbrev AffineBase (F K : Type) [Field F] [Group K] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j →
    ∀ (D : Equation F H W), InnerIrreducible (projective (genuine D.linear)) (MonoidHom.id H) →
      Plan R fee (fibre D) (finrank F W)

abbrev SmallerAffine (F K : Type) [Field F] [Group K] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (n : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j → finrank F W < n →
    ∀ (D : Equation F H W), Plan R fee (fibre D) (finrank F W)

def affineBelow (s : Splitter F) (leaf : AffineBase F K R fee) (n : ℕ) :
    SmallerAffine F K R fee n := by
  induction n with
  | zero =>
    intro H W _ _ _ _ _ j hj lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro H W _ _ _ _ _ j hj lt D
    cases s (genuine D.linear) with
    | inl h => exact leaf j hj D h.down
    | inr b =>
      have h : D.linear.Stable b.space := b.stable
      obtain ⟨hq,hl⟩ := proper_dimensions b.nonzero b.proper
      let first := ih j hj (lt_of_lt_of_le hq (Nat.le_of_lt_succ lt)) (projected D h)
      refine widen ?_ b.space.finrank_quotient_add_finrank.le
      refine sequence (projects D h) first ?_
      intro c hc
      let rest := ih (j.comp (Tail.group c).subtype) (hj.comp Subtype.val_injective)
        (lt_of_lt_of_le hl (Nat.le_of_lt_succ lt)) (tailEquation D h c hc)
      exact finish rest (affineRestore D h c hc)

def affinePrime (s : Splitter F) (leaf : AffineBase F K R fee) : Affine F K R fee 1 := by
  intro H W _ _ _ _ _ j hj D
  rw [one_mul]
  exact affineBelow s leaf (finrank F W + 1) j hj (Nat.lt_succ_self _) D

end Cut

end Mixed
end GI.LogSquared.Positions
end

