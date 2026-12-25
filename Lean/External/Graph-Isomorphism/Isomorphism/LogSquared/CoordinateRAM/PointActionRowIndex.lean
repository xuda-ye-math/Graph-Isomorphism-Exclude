module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMovingExists

@[expose] public section

/-! # Trace the outer permutation with the actual row type instances -/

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


variable (g : Element (board C c main a hs))
theorem rowFixed (v : C.activeSlots ⊕ C.otherSlots) (hv : ¬movable C c main a v) :
    (rowGrid C c main a hs hl g).M.π (rowGrid C c main a hs hl g).g v = v := by
  have w := @GI.Vector.Coordinates.Slots.fixed_index _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _ _ _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a))) g v hv
  dsimp only [rowGrid,SchemeEntry.grid]
  exact w

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
