module

public import GIReduce.LogSquared.Positions.TreeDualProjection

@[expose] public section

/-!
# Install both actions at the original inherited width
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

variable {p r : ℕ} [Finite F] [CharP F p] [Finite G] [Finite V]
    [IsSemisimpleModule (Family.algebra σ) V] (k : High G p r)

def Agrees {w : ℕ} (s : Site G (quiet σ k.E).range k.T (sectionBits r))
    (c : Account p r w s) : Prop :=
    s.E = k.E ∧ s.K = innerPreimage σ k.E ∧
    s.passive = (quiet σ k.E).rangeRestrict ∧
    (∀ x : k.E, ∃ y : s.K, y.val = x.val ∧ s.p (s.read y) = k.projection x) ∧
    c.fixedWidth = inheritedWidth F (stationary (σ.comp k.E.subtype)) ∧
    (∀ i, (c.piece i).F = F) ∧
    (∀ i, (⟨(c.piece i).n,(c.piece i).tag.pair.model⟩ : Σ m, GI.LogSquared.Models.NaturalCover (k.T i) p m) =
      ⟨k.width i,k.model i⟩)

theorem calibrate (main : CFSG) (hi : Injective σ) {w : ℕ}
    (hr : 0 < r) (hw : w ≤ r) (he : inheritedWidth F V = w) :
    ∃ (s : Site G (quiet σ k.E).range k.T (sectionBits r))
      (c : Account p r w s),
      Agrees σ k s c := by
  subst w
  have hA := account_exists (p := k.projection) (n := k.width) (p₀ := p)
    σ k.E k.model main hi k.onto k.central k.small k.large hr hw
  let h := hA.choose_spec.choose_spec
  exact ⟨hA.choose,hA.choose_spec.choose,h⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

