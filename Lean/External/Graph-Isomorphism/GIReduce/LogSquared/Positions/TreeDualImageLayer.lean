module

public import GIReduce.LogSquared.Positions.TreeDualPassiveJoint
public import GIReduce.LogSquared.Positions.TreePassiveRoundEndpoint

@[expose] public section

/-!
# The image-kernel hypotheses are stable under an arbitrary subgroup inclusion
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

/-- The extra reduction δ records the quotient by the normal primary subgroup.
Only the image of the kernel is charged, including on subgroups. -/
structure ImageLayer (p M : ℕ) : Prop where
  primary : IsPGroup p δ.ker
  inside : δ.ker ≤ f.ker
  central : ∀ x ∈ f.ker, ∀ y, δ y * δ x = δ x * δ y
  mass : Nat.card (f.ker.map δ) ≤ M

theorem image_layer (D : Subgroup G) [D.Normal] (hp : IsPGroup p D) (hi : D ≤ f.ker)
    (hc : f.ker.map (QuotientGroup.mk' D) ≤ center (G ⧸ D))
    (hm : Nat.card (f.ker.map (QuotientGroup.mk' D)) ≤ M) :
    ImageLayer f (QuotientGroup.mk' D) p M where
  primary := by rw [QuotientGroup.ker_mk']; exact hp
  inside := by rw [QuotientGroup.ker_mk']; exact hi
  central x hx y := mem_center_iff.mp (hc (mem_map_of_mem _ hx)) _
  mass := hm

variable {f δ} (h : ImageLayer f δ p M)
include h

theorem ImageLayer.restrict [Finite G] (u : U →* G) (hu : Injective u) :
    ImageLayer (f.comp u) (δ.comp u) p M where
  primary := h.primary.comap_of_injective u hu
  inside _ hx := h.inside hx
  central x hx y := h.central (u x) hx (u y)
  mass := by
    have : Finite (f.ker.map δ) := Finite.of_surjective _ (δ.subgroupMap_surjective f.ker)
    refine le_trans (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective
      (show (f.comp u).ker.map (δ.comp u) ≤ f.ker.map δ from ?_))) h.mass
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨u x,hx,rfl⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

