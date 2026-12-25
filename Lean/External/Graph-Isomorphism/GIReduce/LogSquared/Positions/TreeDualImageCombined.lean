module

public import GIReduce.LogSquared.Positions.TreeDualImageExtend

@[expose] public section

/-!
# A simultaneous splitting bound for all direct branches after one restriction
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
open Function GI.FiniteAlgebra GI.LogSquared.Classical.Natural
variable {G H Q U : Type} [Group G] [Group H] [Group Q] [Group U]
    {p M : ℕ} (f : G →* H) (δ : G →* Q)
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (A : ProjectiveRight F G V)


variable (h : ImageLayer f δ p M) (hs : scalarOn δ A)

open Module Polynomial
variable [Finite G] [Finite F] [Module.Finite F V] [Fact p.Prime] [CharP F p]

omit [Module.Finite F V] [Fact p.Prime] [CharP F p] [Finite F] in
include hs in
theorem split_after {L : Subgroup G} (hl : ∀ g ∈ L, ∀ k ∈ f.ker, Discrepancy.Exact A g k)
    (E : Type) [Field E] [Algebra F E]
    (he : ∀ c : Fˣ, Polynomial.Splits
      ((X : E[X])^Nat.card (f.ker.map δ) - C (algebraMap F E c))) :
    SplitAction ((extendAction A E).comap L.subtype) (f.comp L.subtype)
      (Nat.card (f.ker.map δ)) where
  positive := by
    have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
    exact Nat.card_pos
  exact_lifts g k hk := extend_exact A E (hl g.val g.property k.val hk)
  splits k hk := by
    obtain ⟨c,hc⟩ := common_power f δ A hs k.val hk
    refine ⟨1,algebraMap F E c,?_,he c⟩
    rw [Units.val_one,one_smul]
    exact extend_power A E hc

include h in
theorem split_bound (hi : InnerIrreducible A (MonoidHom.id G)) :
    ∃ (L : Subgroup G) (d : ℕ), L.Normal ∧ L.index ≤ M ∧ 0 < d ∧ d ≤ M^2 ∧
      ∀ (E : Type) [Field E] [Algebra F E] [Finite E], finrank F E = d →
        SplitAction ((extendAction A E).comap L.subtype) (f.comp L.subtype)
          (Nat.card (f.ker.map δ)) := by
  obtain ⟨L,hn,hb,hl⟩ := commuting_exists f δ A h hi
  have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
  obtain ⟨d,hd,hu,he⟩ := common_extension F (p := p) (Nat.card_pos (α := ↥(f.ker.map δ)))
  refine ⟨L,d,hn,hb,hd,hu.trans (Nat.pow_le_pow_left h.mass _),?_⟩
  intro E _ _ _ hr
  exact split_after f δ A (primary_projective δ A h.primary hi) hl E (he E hr)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

