module

public import Isomorphism.LogSquared.FrameRAM.BandInput

@[expose] public section

/-! # One fiber calculation for the common cut and both endpoint intersections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.Common Blocks Blocks.Sections
namespace Bands
variable {p : ℕ} [Fact p.Prime] {A G : Type} [Ring A] [Group G]
    [Algebra (ZMod p) A] {M : Layer A (ZMod p) G}
namespace Data
variable (d : Data M)

abbrev meet (xs : List M.W) := Fiber.slice (axes d.base) LinearMap.id d.rows xs

theorem meet_span {xs : List M.W} {X : Submodule A M.W}
    (hx : rowSpan (ZMod p) xs = X.restrictScalars (ZMod p)) :
    rowSpan (ZMod p) (d.meet xs) = (X ⊓ M.band).restrictScalars (ZMod p) := by
  rw [meet,Fiber.slice_span,d.spans,hx]
  rfl

abbrev common := d.meet d.products

theorem common_span : rowSpan (ZMod p) d.common =
    (Sections.cut M.band).restrictScalars (ZMod p) :=
  d.meet_span d.products_span

abbrev quotient := FactorSpace.basis d.base d.common d.common_span
abbrev project := (Sections.cut M.band).mkQ.restrictScalars (ZMod p)
abbrev sectionMap := FactorSpace.sectionMap d.base d.common d.common_span

abbrev bandRows := d.rows.map (project (M := M))
abbrev points (x : M.W) := (d.meet (d.cyclic x)).map (project (M := M))

theorem band_span :
    rowSpan (ZMod p) d.bandRows = (Motion.band M).restrictScalars (ZMod p) := by
  rw [bandRows,row_span_map,d.spans,Motion.band,Submodule.restrictScalars_map]

theorem points_span {x : M.W} {X : Submodule A M.W} (h : X = Submodule.span A {x}) :
    rowSpan (ZMod p) (d.points x) = (Sections.slice M.band X).restrictScalars (ZMod p) := by
  rw [points,row_span_map,d.meet_span (d.cyclic_span x),Sections.slice,h,
    Submodule.restrictScalars_map]

end Data
end Bands

end GI.LogSquared.FrameRAM
end
