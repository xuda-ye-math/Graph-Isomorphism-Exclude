module

public import GIReduce.LogSquared.Positions.TreeDualSocleKernel

@[expose] public section

/-!
# Control simple sections one normal layer at a time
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
open Function
variable {G Q : Type} [Group G] [Group Q] {b : ℕ}

theorem small_below (L N : Subgroup G) [L.Normal] [N.Normal] (hn : N ≤ L)
    (hl : Small b (G ⧸ L)) (h : Small b (L ⧸ N.subgroupOf L)) :
    Small b (G ⧸ N) := by
  apply Small.extension (QuotientGroup.map N L (MonoidHom.id G) hn) _ hl
  rw [QuotientGroup.ker_map N L (MonoidHom.id G) hn]
  change Small b (L.map (QuotientGroup.mk' N))
  let f := (QuotientGroup.mk' N).subgroupMap L
  have hk : N.subgroupOf L ≤ f.ker := by
    intro x hx
    exact Subtype.ext ((QuotientGroup.eq_one_iff x.val).mpr hx)
  apply h.section_of (IsSection.of_surjective (QuotientGroup.lift _ f hk) _)
  intro x
  obtain ⟨y,rfl⟩ := (QuotientGroup.mk' N).subgroupMap_surjective L x
  exact ⟨QuotientGroup.mk' _ y,rfl⟩

theorem small_mod_kernel (f : G →* Q) (h : Small b Q) (N : Subgroup G) [N.Normal]
    (he : N = f.ker) : Small b (G ⧸ N) := by
  subst N
  let e := (QuotientGroup.quotientKerEquivRange f).symm
  exact (h.subgroup f.range).section_of (IsSection.of_surjective e.toMonoidHom e.surjective)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

