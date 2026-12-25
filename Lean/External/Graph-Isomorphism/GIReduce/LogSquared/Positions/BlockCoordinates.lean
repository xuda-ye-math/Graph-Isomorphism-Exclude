module

public import GIReduce.LogSquared.Positions.BlockQuotientList

@[expose] public section

/-!
# Block coordinates on the quotient determined by the actual residual subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

variable (p : Layer A k G) (N : Subgroup G) [N.Normal]
    (check : G → Bool) (ok : ∀ g, check g = true ↔ g ∈ N) (s : List G) (cap : ℕ)

structure Coordinates where
  F : Type
  [field : Field F]
  I : Type
  [finiteI : Fintype I]
  [eqI : DecidableEq I]
  D : Centers F (G ⧸ N) I
  [eqIso : ∀ i j, DecidableEq (Iso D i j)]
  [extensions : ∀ i, Algebra k (D.K i)]
  M : ArrayData D
  coord : (p.band.map (cut p.band).mkQ) ≃ₗ[k] M.carrier
  embeds : ∀ i, Embeds (M.left i)
  l : List I
  allI : ∀ i, i ∈ l
  nodup : l.Nodup
  X : Type
  ρ : RightAction G X
  x : I → X
  y : I → X
  shape : Parameters D (M.profile k) (QuotientGroup.mk' N) ρ x y
  encoding : Encoding D (QuotientGroup.mk' N) ρ x y p.slices (slice p.band p.left) (slice p.band p.right)
  sites : ∀ q, Site D (Scan.values N check ok s cap) (M.profile k) l (QuotientGroup.mk' N)
    (Scan.representative N check ok s cap) ρ x y q

attribute [instance] Coordinates.field Coordinates.finiteI Coordinates.eqI Coordinates.eqIso
  Coordinates.extensions

variable {p N check ok s cap} (a : Coordinates p N check ok s cap)
    [Finite G] {P : Type} [Fintype P] [DecidableEq P] [DecidableEq G]
    (domain : GI.Service.Domain G P)

include a in
def Coordinates.install (hs : listGroup s = ⊤) (hc : N.index ≤ cap) {b : ℕ}
    (hp : Periods (G ⧸ N) b) : Presentation p b where
  F := a.F
  H := G ⧸ N
  I := a.I
  D := a.D
  M := a.M
  coord := a.coord
  embeds := a.embeds
  s := Scan.values N check ok s cap
  allH := Scan.all N check ok s cap hs hc
  nodupH := Scan.distinct N check ok s cap
  periods := hp
  l := a.l
  allI := a.allI
  nodup := a.nodup
  π := QuotientGroup.mk' N
  τ := Scan.representative N check ok s cap
  section_ok := Scan.section_ok N check ok s cap hs hc
  kernel := domain.reduce (smallGenerators N check ok s cap)
  generates := by
    rw [domain.reduce_eq, (smallGenerators_spec N check ok s cap hs hc).1,QuotientGroup.ker_mk']
  X := a.X
  ρ := a.ρ
  x := a.x
  y := a.y
  shape := a.shape
  encoding := a.encoding
  sites := a.sites
  Y := P
  domain := domain

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

