module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionTrace

@[expose] public section

/-! # Identify the packet in the native schedule without unfolding the work record -/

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


def rowPacket : StackRead.Packet :=
  tracePacket C c main a (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a)

theorem rowPacket_eq :
    let _ := (schedule C c main a hs f hd x).types
    (scheduledSetup C c main a hs f hd x).packet = rowPacket C c main a hs := by
  exact tracePacket_eq C c main a f (ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a)
    x.1
    x.2
end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
