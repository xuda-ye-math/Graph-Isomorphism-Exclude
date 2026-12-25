module

public import GIReduce.LogSquared.Positions.TreeDualSplit

@[expose] public section

/-!
# The ambient actions on both summands and the inner preimage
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

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) (E : Subgroup G) [E.Normal]

theorem normalizes : Clifford.Normalized (σ.comp E.subtype) σ.range := by
  rintro ⟨_,g,rfl⟩ a
  refine ⟨MulAut.conjNormal g a,?_⟩
  change σ g * σ a.val * (σ g)⁻¹ = σ (g * a.val * g⁻¹)
  rw [map_mul,map_mul,map_inv]

abbrev quiet := part σ (fixed_normal _ _ (normalizes σ E))
abbrev loud := part σ (moving_normal _ _ (normalizes σ E))

theorem quiet_kernel : E ≤ (quiet σ E).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact (part_val σ _ g x).trans (x.property ⟨g,hg⟩)

theorem quiet_small {b : ℕ} (hs : Small b (G ⧸ E)) : Small b (quiet σ E).range := by
  apply hs.section_of
  apply IsSection.of_surjective
  apply QuotientGroup.lift_surjective_of_surjective E _ (quiet σ E).rangeRestrict_surjective
  exact fun g hg => MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp (quiet_kernel σ E hg)))

theorem loud_restrict : (loud σ E).domRestrict E = active (σ.comp E.subtype) := by
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  exact Subtype.ext ((part_val σ _ g.val x).trans (part_val (σ.comp E.subtype) _ g x).symm)

def innerPreimage := (E.map (loud σ E)).comap (loud σ E)

theorem inner_eq : innerPreimage σ E = E ⊔ (loud σ E).ker := comap_map_eq _ _

instance inner_normal : (innerPreimage σ E).Normal := by
  rw [inner_eq]
  infer_instance

theorem le_inner : E ≤ innerPreimage σ E := by
  rw [inner_eq]
  exact le_sup_left

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

