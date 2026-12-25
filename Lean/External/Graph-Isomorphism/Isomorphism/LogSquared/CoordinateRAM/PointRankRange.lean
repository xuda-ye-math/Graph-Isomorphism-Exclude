module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankPresentation

@[expose] public section

/-! # Test a proposed label by transporting the displayed frame columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport
abbrev operator (t : Query) (g : HeavyProduct t.a.D) :=
  ((GI.LogSquared.Positions.Mixed.Chart.productAction t.a.D t.model).act g).toLinearMap

abbrev moved (t : Query) (g : HeavyProduct t.a.D) :=
  (columns t.left).map (t.operator g)

theorem column_range (t : Query) (x : Stack.Rows t.F t.V t.k) :
    rowSpan t.F (columns x) = x.range := by
  have e : columns x = ((List.finRange t.k).map (Pi.basisFun t.F (Fin t.k))).map x := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => by simp [Pi.basisFun_apply]
  rw [e,Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]

theorem rangeTest (t : Query) (g : HeavyProduct t.a.D) :
    rowSpan t.F (t.moved g) = rowSpan t.F (columns t.right) ↔ g ∈ t.wanted := by
  unfold wanted rowSolutions moved
  rw [Stack.exact_set _ _ _ t.left_injective t.right_injective,
    rowSpan_map,column_range,column_range]
  rfl

theorem primeTest (t : Query) (g : HeavyProduct t.a.D) :
    rowSpan t.Z (ExtensionRows.expand t.c (t.moved g)) =
    rowSpan t.Z (ExtensionRows.expand t.c (columns t.right)) ↔ g ∈ t.wanted := by
  rw [ExtensionRows.expand_span,ExtensionRows.expand_span,Submodule.restrictScalars_inj]
  exact rangeTest t g

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
