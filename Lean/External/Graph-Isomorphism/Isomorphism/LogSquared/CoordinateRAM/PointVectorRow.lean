module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorSite

@[expose] public section

/-! # Read the vector count at any heavy position by its slot origin -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

open GI.Position.Equalizer GI.Position.Batches.Mixed
open GI.RAM.Quartic

variable (v : Branch)

theorem row_count (r : v.z.Row) (e : v.z.tag r = 0)
    (h : Cutoff.threshold v.z.N.action.weight ≤
      v.z.R.widthByType v.z.c v.z.main v.z.O v.D
        ((v.z.R.layout v.z.c v.z.main v.z.O v.D).color r)) :
    vectorCountAt v.z.R v.z.c v.z.main v.z.O v.D r =
      selectedVectors v.z.C (v.z.O.embed (v.z.O.kind (v.z.origin r))) := by
  cases r with
  | inl x =>
    dsimp only [Input.origin,Sum.elim]
    exact at_row v.z.R v.z.c v.z.main v.z.O v.D x h
  | inr z =>
    dsimp only [Input.tag,Sum.elim] at e
    exact absurd e (Nat.succ_ne_zero _)

theorem alphabet_count (a : PointBoard) (j : GI.LogSquared.Positions.Mixed.Chart.Heavy a.A a.w a.u) :
    a.heavySize j = (a.D.chart (a.A.color j.val)).vectors.rows.length := rfl

theorem site_count (j : v.HeavySite) :
    v.board.heavySize j =
      selectedVectors v.z.C (v.z.O.embed (v.z.O.kind (v.sourceAt j))) := by
  have t := v.row_count j.val (v.isMarked j).1 (v.cutoff j)
  refine (alphabet_count v.board j).trans ?_
  dsimp only [board,atlas,vectorCountAt,sourceAt] at t ⊢
  with_reducible_and_instances exact t

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
