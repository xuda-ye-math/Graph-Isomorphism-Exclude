module

public import Isomorphism.LogSquared.CoordinateRAM.PointVectorBlock

@[expose] public section

/-! # Identify the alphabet of a heavy site with its active-slot recognition result -/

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

abbrev HeavySite := GI.LogSquared.Positions.Mixed.Chart.Heavy v.board.A v.board.w v.board.u
abbrev spot (j : v.HeavySite) := Ordered.index v.board.places j.val

theorem spot_eq (j : v.HeavySite) : v.position (v.spot j) = j.val :=
  (Ordered.index v.board.places).symm_apply_apply j.val

theorem cutoff (j : v.HeavySite) :
    Cutoff.threshold v.z.N.action.weight ≤
      v.z.R.widthByType v.z.c v.z.main v.z.O v.D
        ((v.z.R.layout v.z.c v.z.main v.z.O v.D).color j.val) := by
  have e := j.property
  dsimp only [board] at e
  unfold Cutoff.threshold
  with_reducible_and_instances exact e

theorem isMarked (j : v.HeavySite) : v.markedHeavy j.val := by
  apply (v.heavy_row j.val).mp
  rw [← v.z.R.identical v.z.c v.z.main v.z.O v.D]
  exact v.cutoff j

abbrev sourceAt (j : v.HeavySite) := v.z.origin j.val

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
