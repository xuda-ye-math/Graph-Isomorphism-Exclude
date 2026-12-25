module

public import Isomorphism.LogSquared.CoordinateRAM.PointSelection
public import Isomorphism.LogSquared.CoordinateRAM.PointProducts
public import Isomorphism.LogSquared.CoordinateRAM.PointLocal

@[expose] public section

/-! # Link a position address to the chart chosen by the generator scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape

structure Branch where
  z : Input
  [whole : Fintype (Whole z.C z.c z.main z.O)]
  D : SlotOrbit (z.R.blockPerm z.c z.main z.O)
  inside : List (z.R.here z.c z.main z.O)

namespace Branch
attribute [instance] whole
variable (b : Branch)

abbrev here := b.z.R.here b.z.c b.z.main b.z.O
abbrev actual := b.z.R.actual b.z.c b.z.main b.z.O b.D

abbrev atlas : Atlas (b.z.R.layout b.z.c b.z.main b.z.O b.D)
    (b.z.R.widthByType b.z.c b.z.main b.z.O b.D) (Cutoff.slots b.z.N.action.weight) b.z.p where
  positionOrder := b.z.R.positionOrder b.z.c b.z.main b.z.O
  chart i := (b.z.R.rowPick b.z.c b.z.main b.z.O b.D i).chart
  heavy i := (b.z.R.rowPick b.z.c b.z.main b.z.O b.D i).heavy
  trivial i := (b.z.R.rowPick b.z.c b.z.main b.z.O b.D i).trivial

abbrev board : PointBoard where
  G := OrbitTable.Base b.D (b.z.R.Local b.z.c b.z.main b.z.O)
  X := b.z.Row
  I := b.z.R.Types b.z.c b.z.main b.z.O b.D
  A := b.z.R.layout b.z.c b.z.main b.z.O b.D
  w := b.z.R.widthByType b.z.c b.z.main b.z.O b.D
  u := Cutoff.slots b.z.N.action.weight
  p := b.z.p
  D := b.atlas
  s := b.inside.map b.actual

abbrev scan (z : Input) [Fintype (Whole z.C z.c z.main z.O)] (s : List z.R.group)
    (hs : listGroup s = z.R.limit z.c z.main z.O) : Branch where
  z := z
  D := z.R.scanBlocks z.c z.main z.O s hs
  inside := z.R.inside z.c z.main z.O s hs

end Branch
end PositionTape

open PositionTape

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


abbrev input : PositionTape.Input where
  p := p
  d := d
  P := P
  N := N
  C := C
  R := original C c main a
  c := c
  main := main
  O := orbits C

abbrev chosenBranch : PositionTape.Branch :=
  @PositionTape.Branch.scan (input C c main a)
    (inferInstanceAs (Fintype (Whole C c main (orbits C))))
    (generatorsAt C c main a n) (ready C c main hs a)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
