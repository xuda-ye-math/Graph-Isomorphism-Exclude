module

public import GIReduce.LogSquared.Positions.TreeDualAmbient

@[expose] public section

/-!
# The passive image inherits smallness, complete reducibility and its exact order budget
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

open Module
theorem range_semisimple [IsSemisimpleModule (Family.algebra σ) V] :
    IsSemisimpleModule (Family.algebra σ.range.subtype) V := by
  apply (semisimple_iff _).mpr
  intro X hx
  obtain ⟨Y,hy,hc⟩ := (semisimple_iff σ).mp inferInstance X
    (fun g => hx (σ.rangeRestrict g))
  exact ⟨Y,fun ⟨_,g,hg⟩ => by subst_vars; exact hy g,hc⟩

variable (E : Subgroup G) [E.Normal] [Finite V] [IsSemisimpleModule (Family.algebra σ) V]

theorem parts_rank :
    finrank F (stationary (σ.comp E.subtype)) + finrank F (moving (σ.comp E.subtype)) =
      finrank F V := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  have := restrict_normal σ E
  exact Submodule.finrank_add_eq_of_isCompl (split (σ.comp E.subtype))

omit [Finite V] in
theorem quiet_semisimple : IsSemisimpleModule (Family.algebra (quiet σ E)) (stationary
    (σ.comp E.subtype)) := part_semisimple σ _

theorem quiet_order [Finite F] (main : CFSG) {r : ℕ} (hr : 0 < r)
    (hs : Small (sectionBits r) (G ⧸ E))
    (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r) :
    Nat.clog 2 (Nat.card (quiet σ E).range) ≤ smallRate * (eighth r)^7 *
      (finrank F (stationary (σ.comp E.subtype)) * Nat.clog 2 (Nat.card F)) := by
  have := quiet_semisimple σ E
  have := range_semisimple (quiet σ E)
  have hd := (Nat.le_add_right _ _).trans (parts_rank σ E).le
  have ht := cutoff main (quiet σ E).range.subtype hr (quiet_small σ E hs)
    ((Nat.mul_le_mul_right _ hd).trans hw)
  rwa [subtype_range] at ht

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

