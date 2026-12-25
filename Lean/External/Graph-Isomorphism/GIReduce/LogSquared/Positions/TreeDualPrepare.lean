module

public import GIReduce.LogSquared.Positions.TreeDualCalibrate

@[expose] public section

/-!
# Prepare both local inputs on the very same graded representation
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
variable {F V H X : Type} [Field F] [AddCommGroup V] [Module F V] [Group H] [Group X]
    (l : H →* X) (ψ : X →* (V ≃ₗ[F] V))
    {p r : ℕ}

variable [Finite F] [CharP F p] [Fact p.Prime] [Finite X]
    (a : Graded (projected l ψ) p) (k : High a.τ.range p r)

theorem prepare (main : CFSG) (h : ψ.ker ≤ center X)
    (hr : 0 < r) (hw : inheritedWidth F V ≤ r) :
    Nonempty (Stripped a.τ.rangeRestrict p (Nat.card ψ.ker)) ∧
    ∃ (s : Site a.τ.range (gradedPassive _ a k).range k.T (sectionBits r))
      (c : Account p r (inheritedWidth F V) s),
      Agrees a.τ.range.subtype k s c := by
  have := Graded.faithful_semisimple _ a
  let _ : Finite a.τ.range := Finite.of_surjective _ a.τ.rangeRestrict_surjective
  exact ⟨projected_strip l ψ a h,
    calibrate a.τ.range.subtype k main a.τ.range.subtype_injective hr hw
      (Graded.width _ a)⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

