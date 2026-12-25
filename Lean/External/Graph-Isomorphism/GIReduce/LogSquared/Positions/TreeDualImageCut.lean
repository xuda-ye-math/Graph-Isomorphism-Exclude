module

public import GIReduce.LogSquared.Positions.TreeDualImagePair

@[expose] public section

/-!
# The exact commutation subgroup at an irreducible projective endpoint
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

def commutingPart : Subgroup G := (imagePair f δ A h hs).hom.ker

theorem commuting_normal : (commutingPart f δ A h hs).Normal :=
  MonoidHom.normal_ker _

theorem commuting_iff (x : G) :
    x ∈ commutingPart f δ A h hs ↔ ∀ k ∈ f.ker, Discrepancy.Exact A x k := by
  rw [commutingPart,Discrepancy.Pair.kernel]
  exact ⟨fun he k hk => he ⟨k,hk⟩,fun he k => he k.val k.property⟩

theorem commuting_index [Finite G] :
    (commutingPart f δ A h hs).index ≤ Nat.card (f.ker.map δ) := by
  have hi := character_index _ _ (imagePair_kills f δ A h hs)
  rwa [MonoidHom.range_comp,subtype_range] at hi

variable [Finite G] [Finite F] [Module.Finite F V] [Fact p.Prime] [CharP F p]

include h in
theorem commuting_exists (hi : InnerIrreducible A (MonoidHom.id G)) :
    ∃ L : Subgroup G, L.Normal ∧ L.index ≤ M ∧
      ∀ x ∈ L, ∀ k ∈ f.ker, Discrepancy.Exact A x k := by
  have ha : scalarOn δ A := primary_projective δ A h.primary hi
  exact ⟨commutingPart f δ A h ha,commuting_normal f δ A h ha,
    (commuting_index f δ A h ha).trans h.mass,fun x => (commuting_iff f δ A h ha x).mp⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

