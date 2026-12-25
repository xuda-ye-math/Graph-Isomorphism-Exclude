module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionAttach

@[expose] public section

/-! # Use the ordered fourth-power quotients as the factors of the actual grid -/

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

def rowGrid (g : Element (board C c main a hs)) : TensorEntry.Grid N.powerBase.K :=
  SchemeEntry.grid (dx := (Native.original C c main a).mixedEq c main (orbits C))
    (Y := tableAt C c main a (ready C c main hs a)) (finalScheme C c main) a
    (tensorAt C c main a (scanned C c main a (ready C c main hs a)))
    hl (slotCell C c main a) (basisAt C c main a) g

theorem rowGrid_eval (g : Element (board C c main a hs)) (v : (joined C c main).W a) :
    evaluateScheme C c main a hs g v = (rowGrid C c main a hs hl g).act v := by
  have he := SchemeEntry.grid_eval (dx := (Native.original C c main a).mixedEq c main (orbits C))
    (Y := tableAt C c main a (ready C c main hs a))
    (finalScheme C c main) a
    (tensorAt C c main a (scanned C c main a (ready C c main hs a)))
    hl (slotCell C c main a) (basisAt C c main a) g v
  dsimp only [evaluateScheme,evaluate,schemeModel,rowGrid]
  with_reducible_and_instances exact he

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
