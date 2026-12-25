module

public import GIReduce.LogSquared.Positions.BlockLayerInput

@[expose] public section

/-!
# The remaining presentation data for the slice comparison in a grade
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

structure Presentation (p : Layer A k G) (b : ℕ) where
  F : Type
  [field : Field F]
  H : Type
  [group : Group H]
  I : Type
  [finiteI : Fintype I]
  [eqI : DecidableEq I]
  D : Centers F H I
  [eqIso : ∀ i j, DecidableEq (Iso D i j)]
  [extensions : ∀ i, Algebra k (D.K i)]
  M : ArrayData D
  coord : (p.band.map (cut p.band).mkQ) ≃ₗ[k] M.carrier
  embeds : ∀ i, Embeds (M.left i)
  s : List H
  allH : ∀ g, g ∈ s
  nodupH : s.Nodup
  periods : Periods H b
  l : List I
  allI : ∀ i, i ∈ l
  nodup : l.Nodup
  π : G →* H
  τ : H → G
  section_ok : Function.RightInverse τ π
  kernel : List G
  generates : listGroup kernel = π.ker
  X : Type
  ρ : RightAction G X
  x : I → X
  y : I → X
  shape : Parameters D (M.profile k) π ρ x y
  encoding : Encoding D π ρ x y p.slices (slice p.band p.left) (slice p.band p.right)
  sites : ∀ q, Site D s (M.profile k) l π τ ρ x y q
  Y : Type
  [points : Fintype Y]
  [eqPoint : DecidableEq Y]
  [eqG : DecidableEq G]
  domain : GI.Service.Domain G Y

attribute [instance] Presentation.field Presentation.group Presentation.finiteI Presentation.eqI
  Presentation.eqIso Presentation.extensions Presentation.points Presentation.eqPoint

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

