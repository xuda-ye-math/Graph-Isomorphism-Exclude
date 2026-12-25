module

public import Isomorphism.LogSquared.CoordinateRAM.PointDispatchRow

@[expose] public section

/-! # Relate a lifted answer to the two ordered generator views -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}


def MatchesRow (d : DispatchRow) (v : PositionTape.Branch) {m : ℕ} (s : List (Perm m))
    (r : Bits) : Prop := d.Link v.board s.length r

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


variable {m : ℕ} (u : N.G →* Perm m)

theorem matched :
    MatchesRow (delivery C c main a hs t q B x) (chosenBranch C c main a hs)
      (sourceMoves C c main a (n := n) u) (atlasReply C c main a hs t q B x) := by
  unfold MatchesRow
  rw [sourceMoves,List.length_map]
  exact delivery_link C c main a hs t q B x

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
