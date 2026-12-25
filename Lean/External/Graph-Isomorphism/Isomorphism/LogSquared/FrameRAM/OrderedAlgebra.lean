module

public import Isomorphism.LogSquared.FrameRAM.OrderedSeeds

@[expose] public section

/-! # Generate the exact row algebra and the two cyclic spaces without listing the subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open GI.Position.Batches.Context.Corrections

variable (b : Sheet) (s : List b.group)
abbrev terms := b.lifts.saturated s b.induced (Coordinates.fromBasis b.slotBasis)

theorem terms_span : rowSpan b.node.F (b.terms s) =
    (b.lifts.testAlgebra (listGroup s)).toSubmodule := by
  let : FiniteDimensional b.node.F (RowEnd b.node.F b.U) :=
    Module.Finite.of_basis b.slotBasis
  exact b.lifts.saturated_span s b.induced
    (inducedRows_span b.node.B.coeff b.node.B.space b.rs b.spans)
    (Coordinates.fromBasis b.slotBasis)

abbrev value (v : b.U) : RowEnd b.node.F b.U →ₗ[b.node.F] b.U :=
  (LinearMap.applyₗ v).comp (opLinearEquiv b.node.F).symm.toLinearMap

abbrev images (v : b.U) := (b.terms s).map (b.value v)

theorem images_span (v : b.U) (x : b.Mark) (hs : listGroup s = locker x) :
    rowSpan b.node.F (b.images s v) =
      Batch.generated (Batch.localAlgebra b.lifts (b.node.inside b.B) b.marks x) v := by
  rw [images,row_span_map,b.terms_span,hs]
  ext y
  rw [Batch.generated_iff]
  rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
