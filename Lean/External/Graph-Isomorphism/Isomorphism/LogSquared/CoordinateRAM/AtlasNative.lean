module

public import Isomorphism.LogSquared.CoordinateRAM.AtlasPort
public import GIReduce.LogSquared.Coordinates.NativeProjective

@[expose] public section

/-! # The actual return port of a native line comparison -/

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
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)
    (T : Extension C c main a hs) (D : atlasAt C c main a hs) {b : ℕ}
    (ans : Replies C c main a hs T D b) (v z : (joined C c main).W a)

abbrev chartPerm :=
  ChartNumber.perm (tableAt C c main a hs) D.chart D.positionOrder

abbrev chartGroup :=
  D.subgroup ((original C c main a).joint c main (orbits C) _ hs)

def linePort : AtlasPort where
  G := branchGroup C c main a
  H := (tableAt C c main a hs).ambient
  m := Fintype.card P
  n := (ChartNumber.rows (tableAt C c main a hs) D.chart D.positionOrder).length
  u := (original C c main a).originalPerm c main (orbits C)
  v := chartPerm C c main a hs D
  hu := (original C c main a).original_faithful c main (orbits C)
  hv := ChartNumber.faithful _ _ _
  f := mapAt C c main a hs
  s := (original C c main a).inside c main (orbits C) _ hs
  b := Dispatch.Result.shift D.projection 1
    (Dispatch.Result.shift (chartGroup C c main a hs D).subtype 1 (ans v z).answer)

theorem port_output :
    (linePort C c main a hs T D ans v z).output =
      Solvable.reply ((original C c main a).originalPerm c main (orbits C))
        (lineAt C c main a hs T D ans v z).answer := rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
