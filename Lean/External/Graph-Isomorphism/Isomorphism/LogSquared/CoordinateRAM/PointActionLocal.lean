module

public import Isomorphism.LogSquared.CoordinateRAM.PointStackOperators

@[expose] public section

/-! # Recover the indexed projected base value at a moving position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
open GI.Tables
open RosterRead

variable (a : PointBoard) (g : a.D.lifted.ambient) (z : a.X)

theorem baseColor : a.A.color z = a.shade (a.baseCell g z).1 := by
  rw [shade,← (a.baseEffect g z).1]
  exact (a.D.lifted.color_eq g⁻¹ z).symm

theorem chartLength : (a.locals z).length = (a.D.chart (a.A.color z)).elements.rows.length :=
  List.length_map _

def baseIndex : Fin (a.locals z).length :=
  (a.baseCell g z).2.cast (by
    rw [span,a.chartLength,a.chartLength,← shade,← a.baseColor])

theorem projectedBase :
    (a.D.projection g).val.base z = ((a.locals z).get (a.baseIndex g z)).val := by
  change a.D.read (a.A.color z) (g.val.base z) = _
  rw [(a.baseEffect g z).2,a.entry_at,← a.baseColor]
  have h : (a.baseCell g z).2.val < (a.D.chart (a.A.color z)).elements.rows.length :=
    (a.chartLength z) ▸ (show (a.baseCell g z).2.val < (a.locals z).length
      from (a.baseIndex g z).isLt)
  simp only [atColor,List.getElem?_eq_getElem h,Option.getD_some,Atlas.read_encode,
    locals,ChartNumber.localRows,List.get_eq_getElem,List.getElem_map,baseIndex]
  rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
