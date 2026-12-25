module

public import GIReduce.LogSquared.Positions.TreeDualSocleExistence

@[expose] public section

/-!
# The complete local data of the change at an actual label projection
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
open Function GI.LogSquared.Models
variable {F V H X : Type} [Field F] [AddCommGroup V] [Module F V] [Group H] [Group X]
    (l : H →* X) (ψ : X →* (V ≃ₗ[F] V))
    {p r : ℕ}

/-- Both the passive action and the inherited slots use the same
semisimplification of the projected action. -/
theorem slot_data [Finite F] [Finite X] [Finite V] [CharP F p] [Fact p.Prime]
    (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (hw : inheritedWidth F V ≤ r) (hz : ψ.ker ≤ center X) :
    ∃ (a : Graded (projected l ψ) p) (k : High a.τ.range p r),
      Nonempty (Stripped a.τ.rangeRestrict p (Nat.card ψ.ker)) ∧
      ∃ (s : Site a.τ.range (gradedPassive _ a k).range k.T (sectionBits r))
        (b : Account p r (inheritedWidth F V) s), Agrees a.τ.range.subtype k s b := by
  let a := (graded_exists (projected l ψ) (p := p)).some
  let k := (graded_high (projected l ψ) hw main c a hr).some
  have hp := (three_rates (a := normalCost) (b := lettersCost) (c := scanCost) hr).1
  exact ⟨a,k,prepare l ψ a k main hz hp hw⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

