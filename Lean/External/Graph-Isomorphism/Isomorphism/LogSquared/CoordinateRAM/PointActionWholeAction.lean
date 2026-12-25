module

public import GIReduce.LogSquared.Coordinates.WholeDescent
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepCell

@[expose] public section

/-! # The underlying fourth-power operator descends without scalar loss -/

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

abbrev wholeOperator (u : Row.WholeGroup c main (orbits C) z) :=
  ((copyModel C z.val (orbits C)).comap (localLimit C (orbits C)
    ((orbits C).kind z.val)).subtype).act u

omit [Fintype (Whole C c main (orbits C))] in
theorem wholeDescent (u : Row.WholeGroup c main (orbits C) z)
    (v : Frame.FourthPower.Space N.powerBase.K (C.movingSpace z.val)) :
    (R₀).projectAt z.val (wholeOperator C c main z u v) =
      ((R₀).keptAction c main (orbits C) z).act u ((R₀).projectAt z.val v) := by
  have hn : ¬(simpleSlots C).C z.val := z.property.1
  have w := whole_quotient ((simpleSlots C).optional z.val) ((R₀).label z.val) hn
      ((copyModel C z.val (orbits C)).comap (localLimit C (orbits C)
        ((orbits C).kind z.val)).subtype) u v
  delta Row.keptAction wholeOperator Row.projectAt
  delta SimpleSlots.pieces
  with_reducible_and_instances exact w

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
