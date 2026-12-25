module

public import GIReduce.LogSquared.Positions.TreeCutIntersection

@[expose] public section

/-!
# Restrict to the preimage of the common projection and restore both cosets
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

abbrev Smaller (F K : Type) [Field F] [Group K] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (e n : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j → finrank F W < n →
    ∀ (T : Blocks.Sections.Cover F F H W) (A D : Submodule F W),
      Plan R fee (labels T A D) (charge e A)

abbrev Affine (F K : Type) [Field F] [Group K] {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (e : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j →
    ∀ (E : Equation F H W), Plan R fee (fibre E) (e * finrank F W)

include hb hi in
def step (h₀ : B ≠ ⊥) (h₁ : B ≠ ⊤) (X Y : Submodule F V)
    (child : Smaller F K R fee e (finrank F V)) (aff : Affine F K R fee e) :
    Plan R fee (labels U X Y) (charge e X) := by
  obtain ⟨hq,hl⟩ := proper_dimensions h₀ h₁
  have needed : labels U X Y ⊆ labels U (X ⊔ B) (Y ⊔ B) := by
    intro g hg
    change U.move (X ⊔ B) g = Y ⊔ B
    rw [U.move_sup,show U.move X g = Y from hg,hb g]
  let first := child ι hi hq (U.quotient hb) (X.map B.mkQ) (Y.map B.mkQ)
  refine widen ?_ (split_charge e X B)
  rw [Nat.add_assoc]
  refine sequence needed (rename first (sum_labels U hb)) ?_
  intro c hc
  let T := U.spaceAction c hc
  let A := X.submoduleOf (X ⊔ B)
  let D := (U.move Y c.rep⁻¹).submoduleOf (X ⊔ B)
  let L := B.submoduleOf (X ⊔ B)
  have stable : T.Stable L := (U.restrict _).inside_stable (U.sum_stable c hc)
    (U.stable_restrict _ hb) le_sup_right
  have hs : A ⊔ L = ⊤ := full_sum rfl
  have ht : D ⊔ L = ⊤ := full_sum (U.sum_aligned hb c hc)
  let j := ι.comp (Tail.group c).subtype
  have hj : Function.Injective j := hi.comp Subtype.val_injective
  have lt : finrank F L < finrank F V := (inner_dim F le_sup_right).trans_lt hl
  let second := child j hj lt (T.inside stable) (slice A L) (slice D L)
  refine finish (S := labels U X Y) (W := Tail.smaller c U.spaces X Y) ?_
    (Tail.restore c U.spaces X Y (U.sum_needed hb c hc))
  rw [← inside_cost e X B,← residual_cost e X B]
  refine rename (intersection T stable e hs ht second ?_) (U.sum_smaller hb c hc)
  intro t he
  exact aff (j.comp (Tail.group t).subtype) (hj.comp Subtype.val_injective)
    (residual T stable hs ht t he)

end Cut

end Mixed
end GI.LogSquared.Positions
end

