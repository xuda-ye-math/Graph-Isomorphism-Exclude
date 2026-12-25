module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRowIndex

@[expose] public section

/-! # Track the original slot and the matching mixed-table row -/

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


abbrev rowAt (b : Native.positions C c main a) : (board C c main a hs).X := Sum.inl b

variable (g : Element (board C c main a hs))

theorem rowMoves (v : C.activeSlots ⊕ C.otherSlots) (hv : movable C c main a v) :
    ∃ z : C.activeSlots ⊕ C.otherSlots, ∃ hz : movable C c main a z,
      g.val.outer (rowAt C c main a hs (Native.number C c main a ⟨v,hv⟩)) =
        rowAt C c main a hs (Native.number C c main a ⟨z,hz⟩) ∧
      (rowGrid C c main a hs hl g).M.π (rowGrid C c main a hs hl g).g v = z := by
  have w := @TensorEntry.motion_exists _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _ _ _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a))) g ⟨v,hv⟩
  dsimp only [rowGrid,SchemeEntry.grid]
  exact ⟨w.choose.val,w.choose.property,w.choose_spec⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
