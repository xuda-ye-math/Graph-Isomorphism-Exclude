module

public import Isomorphism.LogSquared.CoordinateRAM.PointWidths

@[expose] public section

/-! # The block span is the chart length at its orbit representative -/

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

variable (v : Branch)
abbrev representative (x : v.Block) := v.D.embed (v.D.kind x)
abbrev localLength (x : v.Block) :=
  (localChart v.z.R v.z.c v.z.main v.z.O x).elements.rows.length

theorem width_rule (x : v.Block) :
    v.width x = v.localLength (v.representative x) := by
  dsimp only [width,sizeAt,localLength,representative]
  with_reducible_and_instances exact block_length v.z.R v.z.c v.z.main v.z.O v.D x

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
