module

public import GIReduce.LogSquared.Positions.TreeDualCentralRead
public import GIReduce.LogSquared.Positions.TreePassiveRoundSylowLift

@[expose] public section

/-!
# Divide out a normal primary subgroup without increasing the old kernel charge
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
variable {X Y G : Type} [Group X] [Group Y] [Group G] {p : ℕ} [Fact p.Prime]
    [Finite X] (f : X →* G) (ψ : X →* Y)

theorem sylow_split (hp : IsPGroup p (f.ker.map ψ))
    (S : Sylow p f.ker) (x : X) (hx : x ∈ f.ker) :
    ∃ y ∈ sylowPart f.ker S, y⁻¹*x ∈ ψ.ker := by
  let g : f.ker →* f.ker.map ψ := ψ.subgroupMap f.ker
  have ho : Surjective g := ψ.subgroupMap_surjective _
  have hu : (S : Subgroup f.ker).map g = ⊤ := by
    rw [← Sylow.coe_mapSurjective ho]
    exact top_unique (IsPGroup.le_sylow_of_normal (hp.to_subgroup _) _)
  obtain ⟨y,hy,he⟩ := hu.ge (mem_top (g ⟨x,hx⟩))
  have h : ψ y.val = ψ x := congrArg Subtype.val he
  exact ⟨y.val,mem_map_of_mem _ hy,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,h,inv_mul_cancel])⟩

omit [Fact p.Prime] in
theorem remaining_kernel (D : Subgroup X) [D.Normal] (u : (X ⧸ D) →* G)
    (hu : ∀ x, u (QuotientGroup.mk' D x) = f x) (hc : ψ.ker ≤ center X)
    (hs : ∀ x ∈ f.ker, ∃ y ∈ D, y⁻¹*x ∈ ψ.ker) :
    u.ker ≤ center (X ⧸ D) ∧ Nat.card u.ker ≤ Nat.card ψ.ker := by
  let v := QuotientGroup.mk' D
  have hk : u.ker ≤ ψ.ker.map v := by
    intro a ha
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D a
    obtain ⟨y,hy,he⟩ := hs x (MonoidHom.mem_ker.mpr ((hu x).symm.trans ha))
    have h : v y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    exact ⟨_,he,by rw [map_mul,map_inv,h,inv_one,one_mul]⟩
  exact ⟨hk.trans ((map_mono hc).trans (map_center_le_center (QuotientGroup.mk'_surjective D))),
    (card_le_of_le hk).trans (Nat.card_le_card_of_surjective _ (v.subgroupMap_surjective _))⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

