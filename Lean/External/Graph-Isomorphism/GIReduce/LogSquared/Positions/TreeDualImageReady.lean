module

public import GIReduce.LogSquared.Positions.TreeDualPassiveImage

@[expose] public section

/-!
# Package one projected position before combining different label groups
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

/-- The caller sees only the two quotients and their charges.
Keep the choice of grading and of the large components local to one position. -/
structure ReadySlot (X : Type) [Group X] (p r w z : ℕ) where
  G : Type
  [group : Group G]
  projection : X →* G
  onto : Surjective projection
  stripped : Stripped projection p z
  fixed : PassiveFactor p r
  J : Type
  [indices : Fintype J]
  T : J → Type
  [groups : ∀ j, Group (T j)]
  [finite : ∀ j, Finite (T j)]
  [simple : ∀ j, IsSimpleGroup (T j)]
  [perfect : ∀ j, Group.IsPerfect (T j)]
  site : Site G fixed.G T (sectionBits r)
  account : Account p r w site
  price : passiveWidth fixed = account.fixedWidth

attribute [instance] ReadySlot.group ReadySlot.indices ReadySlot.groups ReadySlot.finite
  ReadySlot.simple ReadySlot.perfect

variable {F V H X : Type} [Field F] [AddCommGroup V] [Module F V] [Group H] [Group X]
    (l : H →* X) (ψ : X →* (V ≃ₗ[F] V)) {p r : ℕ}
    [Finite F] [Finite X] [Finite V] [CharP F p] [Fact p.Prime]

theorem ready_slot (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (hw : inheritedWidth F V ≤ r) (hz : ψ.ker ≤ center X) :
    Nonempty (ReadySlot l.range p r (inheritedWidth F V) (Nat.card ψ.ker)) := by
  obtain ⟨a,k,⟨d⟩,s,b,he⟩ := slot_data l ψ main c hr hw hz (p := p)
  let _ : Finite a.τ.range := Finite.of_surjective _ a.τ.rangeRestrict_surjective
  exact ⟨{ G := a.τ.range
           projection := a.τ.rangeRestrict
           onto := a.τ.rangeRestrict_surjective
           stripped := d
           fixed := fixedFactor a.τ.range.subtype k s b he hw
           J := k.I
           T := k.T
           site := s
           account := b
           price := fixed_width a.τ.range.subtype k s b he hw }⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

