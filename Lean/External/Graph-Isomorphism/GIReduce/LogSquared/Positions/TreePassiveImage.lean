module

public import GIReduce.LogSquared.Positions.TreePassiveRows

@[expose] public section

/-!
# Bound adaptive quotients with original label periods independent of matrix kernels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable (h : Labels A π f) (B : Finset I)

variable [DecidableEq I] {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x : V) (t k : ℕ)

open Discrepancy
variable (i : Batch.Index A B t k)

abbrev rowLabels := (rows A π f h B R x t k).stabilizer i

def rowInclusion :=
  (source A π f h B R x).subtype.comp (rowLabels A π f h B R x t k i).subtype

abbrev rowProjection :=
  projection (rows A π f h B R x t k) i (Discrepancy.outside f π B)

abbrev rowImage := (rowProjection A π f h B R x t k i).range

def rowKernel := Batch.residual (corrected A π f h B R)
  (rowInclusion A π f h B R x t k i) (rowProjection A π f h B R x t k i).rangeRestrict

instance rowKernel_normal : (rowKernel A π f h B R x t k i).Normal :=
  residual_normal _ _ _ (rowProjection A π f h B R x t k i).rangeRestrict_surjective

theorem image_bounds [Finite S] [∀ j, Finite (T j)] (u b : I → ℕ)
    (hu : ∀ j ∈ B, Nat.card (T j) ≤ 2^u j) (hb : ∀ j ∈ B, Periods (T j) (2^b j)) (L : Subgroup (rowImage A π f h B R x t k i)) :
    Nat.card (L ⧸ (rowKernel A π f h B R x t k i).subgroupOf L) ≤
        2^(2 * ∑ j ∈ B, u j) ∧
    Periods (L ⧸ (rowKernel A π f h B R x t k i).subgroupOf L)
      (2^(2 * ∑ j ∈ B, b j)) := by
  let _ := Finite.of_surjective _ (rowProjection A π f h B R x t k i).rangeRestrict_surjective
  obtain ⟨ho,hp⟩ := Discrepancy.bounds R.action B (joint A π f h) u b hu hb
  obtain ⟨ha,hb⟩ := adaptive_bounds (corrected A π f h B R) (rowInclusion A π f h B R x t k i)
    _ (rowProjection A π f h B R x t k i).rangeRestrict_surjective hp L
  exact ⟨ha.trans ho,hb⟩



end Passive

end Mixed
end GI.LogSquared.Positions
end

