module

public import GIReduce.LogSquared.Positions.TreeDualEscapeMap

@[expose] public section

/-!
# A direct sum of completely reducible actions over the same field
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

open Module Function
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V))

variable {W : Type} [AddCommGroup W] [Module F W] (ρ : G →* (W ≃ₗ[F] W))

theorem escape_direct (h : Escapes σ) (k : Escapes ρ) : Escapes (direct σ ρ) := by
  intro U hu hn
  by_cases hl : ∃ x : V, (x,(0 : W)) ∉ U
  · exact escape_map σ _ h (LinearMap.inl F V W) LinearMap.inl_injective
      (fun g x => Prod.ext rfl (map_zero (ρ g))) U hu hl
  refine escape_map ρ _ k (LinearMap.inr F V W) LinearMap.inr_injective
    (fun g y => Prod.ext (map_zero (σ g)) rfl) U hu ?_
  by_contra hr
  apply hn
  apply top_unique
  rintro ⟨x,y⟩ _
  have h₁ : (x,(0 : W)) ∈ U := not_not.mp fun hx => hl ⟨x,hx⟩
  have h₂ : ((0 : V),y) ∈ U := not_not.mp fun hy => hr ⟨y,hy⟩
  simpa using U.add_mem h₁ h₂

theorem direct_ker (g : G) : direct σ ρ g = 1 ↔ σ g = 1 ∧ ρ g = 1 := by
  constructor
  · intro h
    exact ⟨LinearEquiv.ext fun x => congrArg Prod.fst (DFunLike.congr_fun h (x,0)),
      LinearEquiv.ext fun y => congrArg Prod.snd (DFunLike.congr_fun h (0,y))⟩
  rintro ⟨h,k⟩
  change (σ g).prodCongr (ρ g) = _
  rw [h,k]
  rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

