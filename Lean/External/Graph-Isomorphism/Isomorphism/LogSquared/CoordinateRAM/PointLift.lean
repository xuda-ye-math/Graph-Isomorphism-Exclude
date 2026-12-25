module

public import Isomorphism.LogSquared.CoordinateRAM.PointSource
public import Isomorphism.LogSquared.CoordinateRAM.PointReturn

@[expose] public section

/-! # The source table agrees with the input before the subgroup lift -/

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


variable {m : ℕ} (u : N.G →* Perm m)

theorem chosen_images :
    (chosenBranch C c main a hs).images u = sourceMoves C c main a (n := n) u := by
  dsimp only [PositionTape.Branch.images,chosenBranch,PositionTape.Branch.scan,
    input,Row.inside,Transport.asMembers,sourceMoves]
  rw [List.map_map]
  exact List.attach_map_val (l := generatorsAt C c main a n)
    (f := u.comp (Native.original C c main a).group.subtype)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
