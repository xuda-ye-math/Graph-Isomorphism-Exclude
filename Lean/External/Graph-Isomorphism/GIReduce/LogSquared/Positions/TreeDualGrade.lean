module

public import GIReduce.LogSquared.Positions.TreeDualDirect

@[expose] public section

/-!
# Record a graded action with unchanged dimension and primary loss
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

structure Graded (p : ℕ) where
  W : Type
  [add : AddCommGroup W]
  [modF : Module F W]
  [finite : Finite W]
  τ : G →* (W ≃ₗ[F] W)
  decomposed : Escapes τ
  dimension : finrank F W = finrank F V
  factors : σ.ker ≤ τ.ker
  primary : ∀ x, τ x = 1 → ∃ k : ℕ, σ (x^(p^k)) = 1

attribute [instance] Graded.add Graded.modF Graded.finite

variable {U : Submodule F V} (h : StableSpace σ U)

abbrev above := (stable_unit σ h).quotient ()

theorem trivial_parts (g : G) (he : σ g = 1) :
    part σ h g = 1 ∧ above σ h g = 1 := by
  constructor
  · apply LinearEquiv.ext
    intro x
    exact Subtype.ext ((part_val σ h g x).trans (DFunLike.congr_fun he _))
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := U.mkQ_surjective y
  exact ((stable_unit σ h).quotient_apply (Finset.mem_univ ()) g x).trans
    (congrArg U.mkQ (DFunLike.congr_fun he x))

theorem shear_step {p : ℕ} [Fact p.Prime] [CharP F p] (g : G)
    (ht : part σ h g = 1) (hb : above σ h g = 1) : σ (g^p) = 1 := by
  rw [map_pow]
  apply GI.Linear.PrimePart.shear U
  · intro x hx
    exact (part_val σ h g ⟨x,hx⟩).symm.trans (congrArg Subtype.val
      (DFunLike.congr_fun ht ⟨x,hx⟩))
  intro x
  apply (Submodule.Quotient.eq U).mp
  exact ((stable_unit σ h).quotient_apply (Finset.mem_univ ()) g x).symm.trans
    (DFunLike.congr_fun hb _)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

