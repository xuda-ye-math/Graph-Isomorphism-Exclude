module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPinnedIndex

@[expose] public section

/-! # Read the exact internal map at a retained position from the formal product -/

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


open GI.Vector.Coordinates

variable (g : Element (board C c main a hs)) (j : (Native.original C c main a).Big)

abbrev lettersAt :=
  (Native.original C c main a).split.observeAt (Native.original C c main a).labels
    (Native.original C c main a).J (Native.original C c main a).full j (Atoms.readProduct
    (Native.original C c main a).labels
    ((Native.original C c main a).mixedTable c main (orbits C)
      (scanned C c main a (ready C c main hs a))) g)

theorem retainedMove (hx : ¬movable C c main a (.inl j.val))
    (v : ∀ w, slotsAt C c main a w) :
    (rowGrid C c main a hs hl g).M.move (rowGrid C c main a hs hl g).g v (.inl j.val) =
      (Native.atLarge C c main a j).act (lettersAt C c main a hs g j) (v (.inl j.val)) := by
  have w := @Slots.extension_pinned _ _ _ _ _ _
    ((Native.original C c main a).mixedEq c main (orbits C)) _ _ _
    (tableAt C c main a (ready C c main hs a)) _ _ _
    (tensorAt C c main a (scanned C c main a (ready C c main hs a))) g v (.inl j.val) hx
  dsimp only [rowGrid,SchemeEntry.grid]
  refine w.trans ?_
  exact pinned_large C c main a j hx (Atoms.readProduct
    (Native.original C c main a).labels
    ((Native.original C c main a).mixedTable c main (orbits C)
      (scanned C c main a (ready C c main hs a))) g) (v (.inl j.val))

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
