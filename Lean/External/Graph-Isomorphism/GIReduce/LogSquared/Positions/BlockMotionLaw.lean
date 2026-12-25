module

public import GIReduce.LogSquared.Positions.BlockLayerStep

@[expose] public section

/-!
# The two inner ambiguities on the algebra of an aligned layer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Motion

variable {A G : Type} [Ring A] [Group G]

/-- The order of the twists follows the right action on labels. -/
structure Law (σ : G → A ≃+* A) (N : Subgroup G) : Prop where
  product : ∀ g h, ∃ u : Aˣ, ∀ x, σ h (σ g x) = u.val * σ (g*h) x * (↑u⁻¹ : A)
  kernel : ∀ g ∈ N, ∃ u : Aˣ, ∀ x, σ g x = u.val * x * (↑u⁻¹ : A)

open Sections
theorem Law.ticket {Z k : Type} [AddCommGroup Z] [Module A Z] [Field k]
    [Module k Z] [Algebra k A] [IsScalarTower k A Z] [FiniteDimensional k Z]
    {U : Sections.Cover A k G Z} {N : Subgroup G} (H : Law U.twist N)
    {x y : Z} (t : U.Ticket x y) :
    Law t.input.action.twist (N.subgroupOf (Tail.group t.coset)) :=
  ⟨fun g h => H.product g.val h.val,fun g hg => H.kernel g.val hg⟩

end Motion
end Blocks

end Mixed
end GI.LogSquared.Positions
end

