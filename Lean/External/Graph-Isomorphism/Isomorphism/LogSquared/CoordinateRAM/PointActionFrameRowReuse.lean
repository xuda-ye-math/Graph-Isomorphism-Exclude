module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameReuse
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRowFamily

@[expose] public section

/-! # Identify the source frame with the target frame at the reached slot -/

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

theorem rowReuse : FramePlay.Coherent (rowFamily C c main a hs hl) := by
  intro g w hw
  have t := @samePort _ _ _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a)))
    (slotCell C c main a) (fun z => slotCell C c main a (repSlot C c main a hs z)) g ⟨w,hw⟩
  exact t

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
