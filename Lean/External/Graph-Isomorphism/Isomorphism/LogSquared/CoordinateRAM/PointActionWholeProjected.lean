module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeBridge

@[expose] public section

/-! # Pass an arbitrary measured representative to the kept action -/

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


open GI.Vector.Coordinates.Decompose.Effective
variable {l : List (C.activeSlots ⊕ C.otherSlots)} (hl : Listing l)

open FramePlay GI.Vector.Coordinates

variable (z : Whole C c main (orbits C))
local notation "R₀" => Native.original C c main a

omit [Fintype (Whole C c main (orbits C))] in
theorem wholeProjected (u : Row.WholeGroup c main (orbits C) z)
    (T : Physical.ActiveEnd C z.val) (ht : T = (wholeOperator C c main z u).toLinearMap)
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace z.val)) :
    (R₀).projectAt z.val (T v) =
      ((R₀).keptAction c main (orbits C) z).act u ((R₀).projectAt z.val v) := by
  subst T
  exact wholeDescent C c main a z u v

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
