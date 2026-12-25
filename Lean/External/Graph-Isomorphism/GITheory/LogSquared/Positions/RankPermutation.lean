module

public import GITheory.LogSquared.Positions.Rank
public import GITheory.Vector.Source.Transitive.Classified

@[expose] public section

/-!
# Ranks and individual degrees from a permutation representation
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankThrough
variable {G X : Type} [Group G] [Finite X] (π : G →* Equiv.Perm X)

theorem degree {T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    (p : G →* T) (hp : Surjective p) (hk : π.ker ≤ p.ker) :
    Simple.minIndex T ≤ Nat.card X := by
  obtain ⟨q,hq,_⟩ := Simple.descend_range π p hp hk
  exact Simple.minIndex_le_of_embedsSym
    (IsSection.embedsSym_perm ⟨π.range,q,hq⟩ le_rfl)

def permExponent : ℕ := 2 * CFSG.Scale.outerPower

theorem transitive [Nonempty X] (main : CFSG) (ht : ∀ x y, ∃ g, π g x = y) :
    RankThrough π.ker (Nat.card X ^ permExponent) := by
  intro I _ T _ _ _ _ p hp hk
  refine le_trans ?_ (transitive_image_classified main.factors π ht p hp hk)
  rw [← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ =>
    le_trans (by decide : 2 ≤ 5) (Simple.five_le_minIndex (T := T i))

end RankThrough

end GI.LogSquared.Positions
end

