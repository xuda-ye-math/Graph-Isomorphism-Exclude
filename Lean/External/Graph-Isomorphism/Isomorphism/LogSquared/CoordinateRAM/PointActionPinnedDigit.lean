module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPinnedValue

@[expose] public section

/-! # Name the original position and both original digits of a retained entry -/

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

theorem rowDigit (x : (rowGrid C c main a hs hl g).X)
    (hx : ¬movable C c main a x ∧ ¬lineIndex C c main x) :
    let z := rowGrid C c main a hs hl g
    ∀ (r : Fin (z.width x)) (s : Fin (z.width (z.origin x))),
      ∃ j : (Native.original C c main a).Big, Sum.inl j.val = x ∧
      ∃ u v : Fin (activeWidth C c main a j.val), u.val = r.val ∧ v.val = s.val ∧
        z.value x r s = retainedValue C c main a hs g j u v := by
  obtain ⟨k,hk⟩ := retained_index C c main a x hx.1 hx.2
  subst x
  intro z r s
  exact ⟨k,rfl,rowRetained C c main a hs hl g k hx.1 r s⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
