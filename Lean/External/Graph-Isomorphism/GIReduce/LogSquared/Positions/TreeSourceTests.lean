module

public import GIReduce.LogSquared.Positions.TreeCommonRun

@[expose] public section

/-!
# Taking differences in a common candidate cancels the preliminary alignment
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y} [K.Normal]
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (Y : Subgroup S) [Y.Normal]
    {I : Type} (W : RightAction (sourceGroup R K x) I)

variable (d : Step R K x y)

def homogeneous : Set S :=
  (sourceGroup R K x).subtype '' rowSet E Y W (outsideSource R K x) (outsideSource R K x)

theorem Step.difference {g a : S} (ha : a ∈ d.candidate E Y W)
    (hg : g*a ∈ d.candidate E Y W) : g ∈ homogeneous E Y W := by
  cases d with
  | reject _ => exact False.elim ha
  | accept r =>
    obtain ⟨u,hu,hua⟩ := ha
    obtain ⟨v,hv,hva⟩ := hg
    refine ⟨v*u⁻¹,?_,?_⟩
    · apply (rowSet_relative E Y W _ _ _ u hu).mp
      rw [inv_mul_cancel_right]
      exact hv
    · change u.val*r.tail = a at hua
      change v.val*r.tail = g*a at hva
      rw [← hua,← mul_assoc] at hva
      change v.val*u.val⁻¹ = g
      rw [mul_right_cancel hva,mul_inv_cancel_right]

end Batch

end Mixed
end GI.LogSquared.Positions
end

