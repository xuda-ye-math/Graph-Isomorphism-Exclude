module

public import Isomorphism.LogSquared.CoordinateRAM.AtlasAccess
public import GIReduce.LogSquared.Coordinates.RowAnswers

@[expose] public section

/-! # The native request uses the ordered chart on every branch -/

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
    (t q : ℕ) (B : PreSource.Requests C c main hs t q)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource

theorem request_atlas :
    PreSource.chartsAt C c main hs a =
      (original C c main a).chosenAtlas c main (orbits C) (generatorsAt C c main a n)
        (ready C c main hs a) := rfl

theorem request_order :
    (PreSource.chartsAt C c main hs a).positionOrder =
      (original C c main a).positionOrder c main (orbits C) := rfl

abbrev atlasSize := chartSize C c main a (ready C c main hs a) (PreSource.chartsAt C c main hs a)

def atlasMoves := chartMoves C c main a (ready C c main hs a) (PreSource.chartsAt C c main hs a)

def atlasReply :=
  observedBits C c main a (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a) (B a)
    x.1
    x.2

def returnPort :=
  linePort C c main a (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a) (B a)
    x.1
    x.2

theorem return_reply :
    (returnPort C c main a hs t q B x).projected = atlasReply C c main a hs t q B x :=
  port_bits C c main a (ready C c main hs a) (PreSource.supplied C c main hs a)
    (PreSource.chartsAt C c main hs a) (B a) _ _

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
