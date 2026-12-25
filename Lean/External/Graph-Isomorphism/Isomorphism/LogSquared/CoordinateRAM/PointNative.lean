module

public import Isomorphism.LogSquared.CoordinateRAM.PointMotion
public import Isomorphism.LogSquared.CoordinateRAM.AtlasChosen

@[expose] public section

/-! # The ordered position test on a native branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed

def PointBoard.ofAtlas {G X ι : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ}
    (D : Atlas A w u p) (s : List A.ambient) : PointBoard where
  G := G
  X := X
  I := ι
  A := A
  w := w
  u := u
  p := p
  D := D
  s := s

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


def board := PointBoard.ofAtlas (PreSource.chartsAt C c main hs a)
  ((original C c main a).joint c main (orbits C) _ (ready C c main hs a))

theorem board_count :
    (board C c main a hs).s.length = (generatorsAt C c main a n).length :=
  (original C c main a).joint_size c main (orbits C) _ (ready C c main hs a)

theorem board_size : (board C c main a hs).degree = atlasSize C c main a hs := rfl

theorem board_moves : (board C c main a hs).moves = atlasMoves C c main a hs := rfl

theorem board_positions :
    (board C c main a hs).positions = ((original C c main a).rawPositions c main (orbits C)).dedup :=
  rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
