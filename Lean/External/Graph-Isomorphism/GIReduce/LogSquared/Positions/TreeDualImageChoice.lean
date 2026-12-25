module

public import GIReduce.LogSquared.Positions.TreeDualImagePlan

@[expose] public section

/-!
# Simultaneous splitting on the subgroup used in the comparison plan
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


omit [Module.Finite F V] in
theorem cut_splits :
    ∃ d : ℕ, 0 < d ∧ d ≤ M^2 ∧
      ∀ (E : Type) [Field E] [Algebra F E] [Finite E], finrank F E = d →
        SplitAction ((extendAction A E).comap (commutingPart f δ A h hs).subtype)
          (f.comp (commutingPart f δ A h hs).subtype) (Nat.card (f.ker.map δ)) := by
  have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
  obtain ⟨d,hd,hu,he⟩ := common_extension F (p := p) (Nat.card_pos (α := ↥(f.ker.map δ)))
  refine ⟨d,hd,hu.trans (Nat.pow_le_pow_left h.mass _),?_⟩
  intro E _ _ _ hr
  exact split_after f δ A hs (fun x => (commuting_iff f δ A h hs x).mp) E (he E hr)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

