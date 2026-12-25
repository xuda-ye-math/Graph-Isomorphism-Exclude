module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRowMoves

@[expose] public section

/-! # Expose a slot permutation with the original sum type as its codomain -/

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


def rowSource (g : Element (board C c main a hs)) (v : C.activeSlots ⊕ C.otherSlots) :
    C.activeSlots ⊕ C.otherSlots :=
  (rowGrid C c main a hs hl g).M.π (rowGrid C c main a hs hl g).g v

variable (g : Element (board C c main a hs))
theorem idle (v : C.activeSlots ⊕ C.otherSlots) (hv : ¬movable C c main a v) :
    rowSource C c main a hs hl g v = v :=
  rowFixed C c main a hs hl g v hv

theorem traced (v : C.activeSlots ⊕ C.otherSlots) (hv : movable C c main a v) :
    ∃ z : C.activeSlots ⊕ C.otherSlots, ∃ hz : movable C c main a z,
      g.val.outer (rowAt C c main a hs (Native.number C c main a ⟨v,hv⟩)) =
        rowAt C c main a hs (Native.number C c main a ⟨z,hz⟩) ∧
      rowSource C c main a hs hl g v = z :=
  rowMoves C c main a hs hl g v hv

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
