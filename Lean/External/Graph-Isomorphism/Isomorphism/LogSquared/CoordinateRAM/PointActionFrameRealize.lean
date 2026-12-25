module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionConjugatePort
public import GIReduce.LogSquared.Coordinates.FrameOrbit

@[expose] public section

/-! # Realize the actual target frame by the scanned stabilizer action -/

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

abbrev returnTo (x : Native.positions C c main a) :=
  ((scanned C c main a (ready C c main hs a)).transport x).val

set_option maxHeartbeats 600000 in
theorem rowRealizes :
    (rowGrid C c main a hs hl g).Realizes w (repSlot C c main a hs ⟨w,h⟩)
      (((joined C c main).fixed a).equiv (returnTo C c main a hs (Native.number C c main a ⟨w,h⟩)))
      ((moveAt C c main a hs hl g w h).target) := by
  let O := scanned C c main a (ready C c main hs a)
  let z : Subtype (movable C c main a) := ⟨w,h⟩
  let t := (O.transport (Native.number C c main a z)).val
  have q := FrameScale.orbit_law (narrow C c main a) O (place C c main a)
    (place_step C c main a) (movable C c main a) (Native.number C c main a)
    (number_place C c main a) z (((joined C c main).fixed a).equiv t)
    ((finalScheme C c main).fixed_act a t)
  refine ⟨SlotOrbit.frames (narrow C c main a) O (place C c main a)
    (place_step C c main a) (movable C c main a) (Native.number C c main a)
    (number_place C c main a) z,rfl,?_⟩
  exact q

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
