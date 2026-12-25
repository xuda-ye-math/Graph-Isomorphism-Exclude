module

public import GIReduce.LogSquared.Positions.BlockValueKernel
public import Isomorphism.LogSquared.FrameRAM.DifferenceInput

@[expose] public section

/-! # A displayed basis on the actual difference space -/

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


abbrev Delta (M : Layer A (ZMod p) G) := Differences (factor M)
abbrev High (M : Layer A (ZMod p) G) := M.W ⧸ contact M
abbrev entry : Delta M →ₗ[ZMod p] High M :=
  CyclicValues.value (Sections.project (factor M)) originPoint (ZMod p)

theorem entry_injective : Function.Injective (entry (M := M)) :=
  CyclicValues.injective _ _ (generator M.aligned M.cyclic) (ZMod p)

theorem highTower (M : Layer A (ZMod p) G) : IsScalarTower (ZMod p) A (High M) := by
  constructor
  intro r a y
  refine Submodule.Quotient.induction_on (contact M) y (fun z => ?_)
  exact congrArg (contact M).mkQ (smul_assoc r a z)

attribute [local instance] highTower

abbrev highBasis : Basis (Fin (GI.Auxiliary.Radical.Space.basis d.base d.contactRows
    d.contact_span).1) (ZMod p) (High M) := d.high

abbrev rangeRows : List (High M) :=
  CyclicValues.rows (W := High M) (A := A) (ZMod p) (axes d.highBasis) d.relations d.candidates

theorem range_span : rowSpan (ZMod p) d.rangeRows = (entry (M := M)).range :=
  CyclicValues.span (Sections.project (factor M)) originPoint (generator M.aligned M.cyclic) (ZMod p)
    (axes d.highBasis) d.relations d.candidates d.relation_iff d.candidate_iff

abbrev packed := explicitBasis d.highBasis (entry (M := M)).range d.rangeRows d.range_span
abbrev correspondence := LinearEquiv.ofInjective (entry (M := M)) entry_injective
abbrev deltaBasis : Basis (Fin d.packed.1) (ZMod p) (Delta M) :=
  d.packed.2.map (correspondence (M := M)).symm

theorem entry_delta (j : Fin d.packed.1) : entry (d.deltaBasis j) = (d.packed.2 j).val :=
  congrArg Subtype.val (correspondence.apply_symm_apply (d.packed.2 j))

end Data
end Bands

end GI.LogSquared.FrameRAM
end
