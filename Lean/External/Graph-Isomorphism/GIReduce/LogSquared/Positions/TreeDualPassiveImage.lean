module

public import GIReduce.LogSquared.Positions.TreeDualPassiveFactor

@[expose] public section

/-!
# Keep the full image on the stationary space, including after restriction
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
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) [Finite F] [Finite V] [Finite G] {p r w : ℕ}
    [CharP F p] (k : High G p r)
    (s : Site G (quiet σ k.E).range k.T (sectionBits r))
    (a : Account p r w s)

def fixedFactor (h : Agrees σ k s a) (hw : w ≤ r) : PassiveFactor p r where
  G := (quiet σ k.E).range
  finite := Finite.of_surjective _ (quiet σ k.E).rangeRestrict_surjective
  F := F
  V := stationary (σ.comp k.E.subtype)
  ρ := (quiet σ k.E).range.subtype
  faithful := (quiet σ k.E).range.subtype_injective
  small := s.light
  fits := by
    rw [← h.2.2.2.2.1]
    exact (Nat.le_add_right _ _).trans (a.total.trans hw)
  order := by
    rw [← h.2.2.2.2.1]
    exact a.passiveCost

theorem fixed_width (h : Agrees σ k s a) (hw : w ≤ r) :
    passiveWidth (fixedFactor σ k s a h hw) = a.fixedWidth :=
  h.2.2.2.2.1.symm

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

