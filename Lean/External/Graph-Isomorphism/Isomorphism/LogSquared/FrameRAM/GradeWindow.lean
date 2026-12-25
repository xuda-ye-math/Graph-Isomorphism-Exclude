module

public import Isomorphism.LogSquared.FrameRAM.GradeRead
public import Isomorphism.SingleExponential.Auxiliary.Basis.FactorSpace
public import GIReduce.LogSquared.Positions.BlockLayerStep

@[expose] public section

/-! # Ordered quotient coordinates for a live layer and its cyclic source -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Powers
open Blocks Blocks.Sections

variable {p n : ℕ} [Fact p.Prime] {A V : Type} [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V]

structure Window (p : ℕ) [Fact p.Prime] (A V : Type) [Ring A] [AddCommGroup V]
    [Algebra (ZMod p) A] [Module (ZMod p) V] [Module A V] [IsScalarTower (ZMod p) A V] where
  n : ℕ
  base : Basis (Fin n) (ZMod p) V
  rad : List A
  radical : rowSpan (ZMod p) rad = (Ring.jacobson A).restrictScalars (ZMod p)
  x : V
  xs : List V
  cyclic : rowSpan (ZMod p) xs = (Submodule.span A {x}).restrictScalars (ZMod p)
  depth : ℕ

namespace Window
variable (w : Window p A V)

abbrev low := stage A V (w.depth + 1)
abbrev high := stage A V w.depth
abbrev lowRows := level w.rad w.base (w.depth + 1)
abbrev highRows := level w.rad w.base w.depth

theorem low_span : rowSpan (ZMod p) w.lowRows = w.low.restrictScalars (ZMod p) :=
  level_span w.rad w.base w.radical _

abbrev quotient := FactorSpace.basis w.base w.lowRows w.low_span
abbrev sectionMap := FactorSpace.sectionMap w.base w.lowRows w.low_span
abbrev project := w.low.mkQ.restrictScalars (ZMod p)
abbrev band := layer A V w.depth
abbrev left := Cover.shadow (Submodule.span A {w.x}) (w.depth + 1)
abbrev space := w.left ⊔ w.band
abbrev layerRows := w.highRows.map w.project
abbrev sourceRows := w.xs.map w.project
abbrev spaceRows := w.sourceRows ++ w.layerRows

theorem layer_span : rowSpan (ZMod p) w.layerRows = w.band.restrictScalars (ZMod p) := by
  unfold band Blocks.layer
  rw [layerRows,row_span_map,highRows,level_span _ _ w.radical,Submodule.restrictScalars_map]

theorem source_span : rowSpan (ZMod p) w.sourceRows = w.left.restrictScalars (ZMod p) := by
  rw [sourceRows,row_span_map,w.cyclic,left,Cover.shadow,Submodule.restrictScalars_map]

theorem space_span : rowSpan (ZMod p) w.spaceRows = w.space.restrictScalars (ZMod p) := by
  rw [spaceRows,rowSpan_append,layer_span,source_span,space,Submodule.restrictScalars_sup]

abbrev basis := (explicitBasis w.quotient (w.space.restrictScalars (ZMod p))
    w.spaceRows w.space_span).2

end Window
end Powers

end GI.LogSquared.FrameRAM
end
