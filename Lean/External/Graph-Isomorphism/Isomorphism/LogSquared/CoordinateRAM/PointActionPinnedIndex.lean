module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLineMove

@[expose] public section

/-! # Recover the retained letter index of a fixed nonscalar position -/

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

omit [Fintype (Whole C c main (orbits C))] in
theorem retained_index (x : C.activeSlots ⊕ C.otherSlots)
    (hx : ¬movable C c main a x) (hl : ¬lineIndex C c main x) :
    ∃ j : (Native.original C c main a).Big, Sum.inl j.val = x := by
  let R := Native.original C c main a
  exact ⟨_, R.split.bigIndex_eq (sumIndex C) x
    (Native.outside C c main a x hx hl) (prior_out C c main x hl)⟩

set_option maxHeartbeats 600000 in
omit [Fintype (Whole C c main (orbits C))] in
theorem pinned_large (j : (Native.original C c main a).Big)
    (hx : ¬movable C c main a (.inl j.val))
    (u : ∀ z, Atoms.Product ((Native.original C c main a).labels z))
    (v : slotsAt C c main a (.inl j.val)) :
    let R := Native.original C c main a
    (Native.pinned C c main a (.inl j.val) hx).act u v =
      (Native.atLarge C c main a j).act (R.split.observeAt R.labels R.J R.full j u) v := by
  have hl : ¬lineIndex C c main (.inl j.val) :=
    not_not.mpr ((Native.refined C c main).keep j.val ((Native.original C c main a).compressed j))
  dsimp only
  rw [Native.pinned,dite_eq_right hl]
  rfl

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
