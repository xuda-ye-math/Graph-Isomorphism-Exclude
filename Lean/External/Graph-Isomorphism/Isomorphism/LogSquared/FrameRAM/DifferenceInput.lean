module

public import Isomorphism.LogSquared.FrameRAM.BandProjection

@[expose] public section

/-! # The two quotient spaces and the relations on the distinguished generator -/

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


abbrev contact (M : Layer A (ZMod p) G) := M.left ⊓ M.band
abbrev factor (M : Layer A (ZMod p) G) := Cover.below M.band M.left
abbrev contactRows := d.meet (d.cyclic M.point)
theorem contact_span : rowSpan (ZMod p) d.contactRows =
    (contact M).restrictScalars (ZMod p) :=
  d.meet_span (M.cyclic ▸ d.cyclic_span M.point)

abbrev high := FactorSpace.basis d.base d.contactRows d.contact_span
abbrev raiseHigh := FactorSpace.sectionMap d.base d.contactRows d.contact_span
abbrev toHigh := (contact M).mkQ.restrictScalars (ZMod p)

abbrev low := FactorSpace.basis d.base d.rows d.spans
abbrev toLow := M.band.mkQ.restrictScalars (ZMod p)

abbrev relations := Fiber.rows (axes d.algebra) (axes d.base) (evaluate (M := M) M.point) d.rows
abbrev originPoint := M.band.mkQ M.point

theorem relation_iff (a : A) :
    a ∈ rowSpan (ZMod p) d.relations ↔ a • originPoint (M := M) = 0 := by
  rw [relations,Fiber.span,d.spans,Submodule.mem_comap,originPoint,← map_smul]
  exact (Submodule.Quotient.mk_eq_zero M.band).symm

abbrev candidates := d.rows.map (toHigh (M := M))

theorem candidate_iff (y : M.W ⧸ contact M) :
    y ∈ rowSpan (ZMod p) d.candidates ↔ Sections.project (factor M) y = 0 := by
  rw [candidates,row_span_map,d.spans,← Submodule.restrictScalars_map,
    ← LinearMap.mem_ker,project_kernel]
  rfl

end Data
end Bands

end GI.LogSquared.FrameRAM
end
