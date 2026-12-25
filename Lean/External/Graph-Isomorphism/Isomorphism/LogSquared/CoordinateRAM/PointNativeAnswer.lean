module

public import Isomorphism.LogSquared.CoordinateRAM.PointNativePlan

@[expose] public section

/-! # The planned native computation agrees with the supplied lifted answer -/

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

def nativePlan : (board C c main a hs).BranchPlan (Cutoff.width d N.action.weight) :=
  tracePlan C c main a f (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a)
    x.1
    x.2

set_option maxHeartbeats 1000000 in
theorem native_answer :
    let _ := chartTypes C c main a hs
    (PreSource.suppliedRequests C c main f hd hs a
      x.1
      x.2).answer =
      (nativePlan C c main a hs f x).result := by
  let _ := C.fieldEquality
  exact atlas_answer (PreSource.chartsAt C c main hs a)
    ((original C c main a).linear c main (orbits C)
      ((original C c main a).scanBlocks c main (orbits C) _ (ready C c main hs a)))
    (PreSource.supplied C c main hs a).model (PreSource.supplied C c main hs a).basis main c f
    ((original C c main a).joint c main (orbits C) _ (ready C c main hs a))
    x.1
    x.2 C.scalarBasis

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
