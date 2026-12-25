module

public import GIReduce.LogSquared.Positions.TreeCutCornerChart

@[expose] public section

/-!
# A single remaining existence test for a grade on an aligned layer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections MulOpposite
variable {C F G : Type} [Ring C] [Field F] [Group G] [Algebra F C] [Module.Finite F C]
    (M : Layer Cᵐᵒᵖ F G)
variable [Finite F] [Finite G]
variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def SectionRules : Prop :=
  ∀ (c : RingChart F (allowed M)) (s : ∀ i, Pivot (c.b i))
    [Module (frameRing c.b) (bandImage M)],
    (∀ (a : Cᵐᵒᵖ) (v : bandImage M), (c.π a : frameRing c.b) • v = a • v) →
    ∀ (o : Origin M) (σ : G → correctedGroup M),
    Function.RightInverse σ (forgetCorrection M) →
    ∃ r : ∀ i, RowRule c.b s i (bandImage M) G,
      ∀ i v g, allParts c.b s (bandImage M) (topRead M o ((correctedAction M).act v (σ g))) i =
        rowFormula c.b s i (bandImage M) (r i) (allParts c.b s (bandImage M) (topRead M o v) i) g

theorem grade_of_rules (h : SectionRules M) : Nonempty (Grade p M) := by
  obtain ⟨c⟩ := ring_chart F (allowed M)
  let s := fun i => Classical.choice (has_pivot (c.b i))
  let _ := bandOver M c
  let _ := band_finite M
  obtain ⟨o⟩ := has_origin M
  obtain ⟨t,ht⟩ := (top_onto M o).hasRightInverse
  let l : OriginLift M o := ⟨t,ht⟩
  obtain ⟨σ,hσ⟩ := (corrected_onto M).hasRightInverse
  obtain ⟨r,hr⟩ := h c s (band_over_smul M c) o σ hσ
  let D := chartOfRules M (p := p) c s (band_over_smul M c) o l σ hσ r hr
  obtain ⟨w,hw⟩ := band_target M
  exact ⟨realizedGrade M _ D w (List.finRange c.n) (fun i => List.mem_finRange i)
    (List.nodup_finRange _) hw⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

