module

public import GIReduce.LogSquared.Positions.TreeDualImagePacket

@[expose] public section

/-!
# Pass the splitting condition along the exact quotient and intersection calls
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
open Blocks.Sections
variable {F V G K L : Type} [Field F] [AddCommGroup V] [Module F V]
    [Group G] [Group K] [Group L] (f : K →* L) {n : ℕ}
    {Q : Type} {R : Q → Type} {fee : Q → ℕ} {e : ℕ}
    (ι : G →* K) (hi : Function.Injective ι)
    (U : Blocks.Sections.Cover F F G V)
    (h : SplitAction (Cut.projective U) (f.comp ι) n)
open Cut
variable [Finite G] [FiniteDimensional F V]
    {B : Submodule F V} (hb : U.Stable B)

abbrev SplitSmaller (F : Type) [Field F] (f : K →* L) (d : ℕ) {Q : Type} (R : Q → Type)
    (fee : Q → ℕ) (e n : ℕ) :=
  ∀ {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Module F W] [FiniteDimensional F W],
    ∀ (j : H →* K), Function.Injective j → finrank F W < n →
    ∀ (T : Blocks.Sections.Cover F F H W) (A D : Submodule F W),
      SplitAction (projective T) (f.comp j) d →
      Plan R fee (labels T A D) (charge e A)

include h hb hi in
def split_step (h₀ : B ≠ ⊥) (h₁ : B ≠ ⊤) (X Y : Submodule F V)
    (child : SplitSmaller F f n R fee e (finrank F V)) (aff : Affine F K R fee e) :
    Plan R fee (labels U X Y) (charge e X) := by
  obtain ⟨hq,hl⟩ := proper_dimensions h₀ h₁
  have needed : labels U X Y ⊆ labels U (X ⊔ B) (Y ⊔ B) := by
    intro g hg
    change U.move (X ⊔ B) g = Y ⊔ B
    rw [U.move_sup,show U.move X g = Y from hg,hb g]
  let first := child ι hi hq (U.quotient hb) (X.map B.mkQ) (Y.map B.mkQ)
    (split_down f ι U h hb)
  refine Cut.widen ?_ (split_charge e X B)
  rw [Nat.add_assoc]
  refine Cut.sequence needed (Cut.rename first (sum_labels U hb)) ?_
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
  let second := child j hj lt (T.inside stable) (Cut.slice A L) (Cut.slice D L)
    (split_inside f j T (split_inside f j _ (split_on f ι U h _) (U.sum_stable c hc)) stable)
  refine Cut.finish (S := labels U X Y) (W := Tail.smaller c U.spaces X Y) ?_
    (Tail.restore c U.spaces X Y (U.sum_needed hb c hc))
  rw [← inside_cost e X B,← residual_cost e X B]
  refine Cut.rename (intersection T stable e hs ht second ?_) (U.sum_smaller hb c hc)
  intro t he
  exact aff (j.comp (Tail.group t).subtype) (hj.comp Subtype.val_injective)
    (Cut.residual T stable hs ht t he)


end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

