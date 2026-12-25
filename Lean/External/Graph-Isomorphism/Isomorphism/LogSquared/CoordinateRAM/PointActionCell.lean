module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSlots

@[expose] public section

/-! # Fix each surviving slot basis by the readable fourth-power columns -/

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
open Module GI.Vector.Coordinates


def oldColumns (i : C.activeSlots) :
    SplitColumns N.powerBase.K (Frame.FourthPower.Space N.powerBase.K (C.movingSpace i))
      ((Native.original C c main a).spaceAt i) (Fin (SlotFrame.extent C i)) where
  basis := SlotFrame.tensorBasis C i
  order := List.finRange _
  full := List.mem_finRange
  q := (Native.original C c main a).projectAt i
  inc := ((simpleSlots C).pieces i).four.lift ((Native.original C c main a).label i)
  same := ((simpleSlots C).pieces i).four.lift_eq ((Native.original C c main a).label i)

abbrev activeWidth (i : C.activeSlots) := (oldColumns C c main a i).size

abbrev activeBasis (i : C.activeSlots) := (oldColumns C c main a i).quotientBasis

def slotCell (x : C.activeSlots ⊕ C.otherSlots) :
    Σ m : ℕ, Basis (Fin m) N.powerBase.K (slotsAt C c main a x) := by
  by_cases h : lineIndex C c main x
  · exact ⟨1,(Basis.singleton (Fin 1) N.powerBase.K).map (lineField C c main a x h).symm⟩
  cases x with
  | inr j => exact (h trivial).elim
  | inl i =>
    have he : (Native.refined C c main).rows i = none := not_not.mp h
    exact ⟨_,(activeBasis C c main a i).map (Native.identify C i c main a he).symm⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
