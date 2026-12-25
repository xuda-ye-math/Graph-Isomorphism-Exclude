module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridCell
public import Isomorphism.LogSquared.CoordinateRAM.PointActionLineMove

@[expose] public section

/-! # Evaluate the only local coefficient of a scalar slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (f : PolarFacts) (hd : N.dimension ≤ n)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart


open GI.Vector.Coordinates.Decompose.Effective
variable {l : List (C.activeSlots ⊕ C.otherSlots)} (hl : Listing l)


theorem rowOne (g : Element (board C c main a hs))
    (x : (rowGrid C c main a hs hl g).X) (hx : lineIndex C c main x) :
    ∀ r s, (rowGrid C c main a hs hl g).value x r s = 1 := by
  apply TensorEntry.Grid.idle
  · exact rowFixed C c main a hs hl g x (lines_out C c main a x hx)
  · exact lineMove C c main a hs hl g x hx
  · exact line_width C c main a x hx

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
