module

public import Isomorphism.LogSquared.CoordinateRAM.PointReturn
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionLink

@[expose] public section

/-! # The chart port returns the uncorrected projective answer -/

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


variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)

def lineOutput :=
  Solvable.reply (restrictedPerm C c main a u)
    (Native.lineAt C c main a (ready C c main hs a)
      (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a)
      (B a) x.1 x.2).answer

include view in
theorem output_eq :
    (returnPort C c main a hs t q B x).output =
      lineOutput C c main a hs t q B x u := by
  exact port_finish C c main a (ready C c main hs a)
    (PreSource.supplied C c main hs a) (PreSource.chartsAt C c main hs a) (B a)
    x.1
    x.2 u view

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
