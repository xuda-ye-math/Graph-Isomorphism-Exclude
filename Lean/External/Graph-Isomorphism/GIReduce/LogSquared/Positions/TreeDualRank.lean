module

public import GIReduce.LogSquared.Positions.TreeDualDetect

@[expose] public section

/-!
# Rank accounting for selected summands over the inherited field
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
variable [Finite V] {I : Type} (U : I → Submodule (Family.algebra σ) V)

theorem rank_selected (hu : iSupIndep U) (s : Finset I) :
    (∑ i ∈ s, finrank F ((U i).restrictScalars F)) =
      finrank F ((s.sup U).restrictScalars F) := by
  classical
  let _ : Module.Finite F V := Module.Finite.of_finite
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sup_empty,Submodule.restrictScalars_bot,finrank_bot]
  | @insert i s hi ih =>
    have hd : Disjoint (U i) (s.sup U) := by
      rw [Finset.sup_eq_iSup]
      exact hu.disjoint_biSup (y := (s : Set I)) hi
    have h := ((U i).restrictScalars F).finrank_sup_add_finrank_inf_eq
      ((s.sup U).restrictScalars F)
    rw [← Submodule.restrictScalars_inf,hd.eq_bot,Submodule.restrictScalars_bot,
      finrank_bot,Nat.add_zero] at h
    rw [Finset.sum_insert hi,ih,Finset.sup_insert,Submodule.restrictScalars_sup,h]

theorem rank_budget [Fintype I] (hu : iSupIndep U) :
    (∑ i, finrank F ((U i).restrictScalars F)) ≤ finrank F V := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  rw [rank_selected σ U hu]
  exact Submodule.finrank_le _

theorem width_budget {J : Type} [Fintype J] (hu : iSupIndep U) (e : J ↪ I) :
    (∑ j, finrank F ((U (e j)).restrictScalars F) * Nat.clog 2 (Nat.card F)) ≤
      finrank F V * Nat.clog 2 (Nat.card F) := by
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (rank_budget σ (U ∘ e) (hu.comp e.injective))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

