module

public import GIReduce.LogSquared.Positions.TreeDualGradedImage

@[expose] public section

/-!
# The remaining large-component data for a faithful graded image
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

open GI.LogSquared.Models Function

/-- The output of the large-component argument, before imposing any
restrictions on the group or choosing any new inherited representation. -/
structure High (G : Type) [Group G] (p r : ℕ) where
  E : Subgroup G
  [normal : E.Normal]
  [perfect : Group.IsPerfect E]
  I : Type
  [indices : Fintype I]
  T : I → Type
  [groups : ∀ i, Group (T i)]
  [finite : ∀ i, Finite (T i)]
  [simple : ∀ i, IsSimpleGroup (T i)]
  [nonabelian : ∀ i, Group.IsPerfect (T i)]
  projection : E →* ∀ i, T i
  onto : Surjective projection
  central : projection.ker ≤ center E
  small : Small (sectionBits r) (G ⧸ E)
  large : ∀ i, 2^(sectionBits r) < Nat.card (T i)
  width : I → ℕ
  model : ∀ i, NaturalCover (T i) p (width i)

attribute [instance] High.normal High.perfect High.indices High.groups High.finite High.simple
  High.nonabelian

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) {p r : ℕ} (a : Graded σ p) (k : High a.τ.range p r)

abbrev gradedPassive := quiet a.τ.range.subtype k.E

abbrev gradedSpace := stationary (a.τ.range.subtype.comp k.E.subtype)

theorem fixed_semisimple [Finite G] :
    IsSemisimpleModule (Family.algebra (gradedPassive σ a k).range.subtype)
      (gradedSpace σ a k) := by
  have := Graded.faithful_semisimple σ a
  have := quiet_semisimple a.τ.range.subtype k.E
  exact range_semisimple _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

