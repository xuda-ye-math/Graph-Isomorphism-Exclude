module

public import Isomorphism.LogSquared.CoordinateRAM.PointAtlasPlan
public import Isomorphism.LogSquared.CoordinateRAM.PointNative
public import Isomorphism.LogSquared.RowTable

@[expose] public section

/-! # Construct the plan for the two actual samples at a native chart -/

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

abbrev chartTypes : Fintype (board C c main a hs).I :=
  atlasTypes (PreSource.chartsAt C c main hs a)
    ((original C c main a).joint c main (orbits C) _ (ready C c main hs a))

variable (s : listGroup (generatorsAt C c main a n) = cut C c main a)
    (T : Extension C c main a s) (D : atlasAt C c main a s) (v z : (joined C c main).W a)

abbrev traceBoard := PointBoard.ofAtlas D
  ((original C c main a).joint c main (orbits C) _ s)

set_option maxHeartbeats 950000 in
def tracePlan : (traceBoard C c main a s D).BranchPlan (Cutoff.width d N.action.weight) := by
  let _ := C.fieldEquality
  exact atlasPlan D ((original C c main a).linear c main (orbits C)
    ((original C c main a).scanBlocks c main (orbits C) _ s)) T.model T.basis main c f
    ((original C c main a).joint c main (orbits C) _ s) v z C.scalarBasis

end Tape
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
