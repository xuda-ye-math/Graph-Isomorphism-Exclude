module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRow

@[expose] public section

/-! # Match the grid domain to the native moving predicate -/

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

open FramePlay GI.Vector.Coordinates

variable (g : Element (board C c main a hs)) (w : (rowGrid C c main a hs hl g).X)
    (h : movable C c main a w)

def moveAt (hw : movable C c main a w) :
    let z := rowGrid C c main a hs hl g
    Passage N.powerBase.K (z.width w) (z.width (z.origin w)) :=
  rowPassage C c main a hs hl g ⟨w,hw⟩

theorem moveAt_value :
    let z := rowGrid C c main a hs hl g
    ∀ (r : Fin (z.width w)) (s : Fin (z.width (z.origin w))),
    (moveAt C c main a hs hl g w h).entry r s =
      (z.rescale (rowScale C c main a hs)).value w r s :=
  rowPassage_value C c main a hs hl g ⟨w,h⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
