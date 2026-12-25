module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkRead

@[expose] public section

/-! # Read the identical site ranks on the chosen branch and the native action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape

namespace Branch

abbrev asActor (b : Branch) (g : b.board.A.ambient) : b.Actor := by
  with_reducible_and_instances exact g

theorem rankAction (b : Branch) (g : b.board.A.ambient) (s : b.z.Row) :
    (b.board.numberAt ((b.asActor g).val.outer s)).val =
      (b.board.numberAt (g.val.outer s)).val := rfl

end Branch

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
