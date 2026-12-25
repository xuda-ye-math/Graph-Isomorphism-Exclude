module

public import GIReduce.LogSquared.Positions.TreeDualSocle
public import GIReduce.LogSquared.Positions.TreeDualPart

@[expose] public section

/-!
# The common fixed space and the span of differences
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
    (σ : G →* (V ≃ₗ[F] V))

def stationary : Submodule F V where
  carrier := {v | ∀ g, σ g v = v}
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx g,hy g]
  zero_mem' := fun _ => map_zero _
  smul_mem' := by
    intro a x hx g
    rw [map_smul,hx g]

def moving := Submodule.span F {v | ∃ (g : G) (x : V), σ g x - x = v}

theorem diff_mem (g : G) (x : V) : σ g x - x ∈ moving σ :=
  Submodule.subset_span ⟨g,x,rfl⟩

theorem fixed_stable : StableSpace σ (stationary σ) := by
  intro g x hx
  rw [show σ g x = x from hx g]
  exact hx

theorem moving_stable : StableSpace σ (moving σ) := by
  intro g x hx
  exact sub_add_cancel (σ g x) x ▸ (moving σ).add_mem (diff_mem σ g x) hx

variable {H : Type} [Group H] (ρ : H →* (V ≃ₗ[F] V))

theorem fixed_normal (hn : Clifford.Normalized σ ρ.range) :
    StableSpace ρ (stationary σ) := by
  intro g x hx a
  obtain ⟨b,hb⟩ := hn (ρ.rangeRestrict g⁻¹) a
  have he : (ρ g)⁻¹ * σ a * ρ g = σ b := by
    change ρ g⁻¹ * σ a * (ρ g⁻¹)⁻¹ = σ b at hb
    rwa [map_inv,inv_inv] at hb
  apply (ρ g).symm.injective
  exact (DFunLike.congr_fun he x).trans ((hx b).trans ((ρ g).symm_apply_apply x).symm)

theorem moving_normal (hn : Clifford.Normalized σ ρ.range) :
    StableSpace ρ (moving σ) := by
  intro g x hx
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact (moving σ).zero_mem)
    (fun _ _ _ _ h k => by rw [map_add]; exact (moving σ).add_mem h k)
    (fun a _ _ h => by rw [map_smul]; exact (moving σ).smul_mem a h) hx
  rintro _ ⟨b,y,rfl⟩
  obtain ⟨c,hc⟩ := hn (ρ.rangeRestrict g) b
  have he : ρ g * σ b = σ c * ρ g := by
    rw [← hc,MonoidHom.coe_rangeRestrict,inv_mul_cancel_right]
  rw [map_sub,show ρ g (σ b y) = σ c (ρ g y) from DFunLike.congr_fun he y]
  exact diff_mem σ c _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

