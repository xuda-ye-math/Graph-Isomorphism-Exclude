module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameBundle
public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleFixed

@[expose] public section

/-! # Use the same quotient basis at every occurrence of the representative -/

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

abbrev repSlot (x : Subtype (movable C c main a)) : C.activeSlots ⊕ C.otherSlots :=
  let O := scanned C c main a (ready C c main hs a)
  place C c main a (O.embed (O.kind (Native.number C c main a x)))

def rowScale : C.activeSlots ⊕ C.otherSlots → N.powerBase.Kˣ :=
  @scaleAt _ _ _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a)))
    (slotCell C c main a) (fun z => slotCell C c main a (repSlot C c main a hs z))

def rowPort (x : Subtype (movable C c main a)) :
    Port N.powerBase.K (slotCell C c main a x.val).1 :=
  @portAt _ _ _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a)))
    (slotCell C c main a) (fun z => slotCell C c main a (repSlot C c main a hs z)) x

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
