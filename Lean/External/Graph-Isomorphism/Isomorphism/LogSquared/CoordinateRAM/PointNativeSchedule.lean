module

public import Isomorphism.LogSquared.CoordinateRAM.PointNativeAnswer
public import Isomorphism.LogSquared.CoordinateRAM.PointPlannedRow

@[expose] public section

/-! # The concrete dispatch carries its scalar program and equality certificate -/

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

def schedule : (delivery C c main a hs scalarCoefficient tracePower
    (PreSource.suppliedRequests C c main f hd hs) x).Plan
      (Cutoff.width d N.action.weight) := by
  dsimp only [delivery,raisedAnswer]
  refine DispatchRow.Plan.mk (types := chartTypes C c main a hs) (nativePlan C c main a hs f x) ?_
  dsimp only
  exact native_answer C c main a hs f hd x

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
