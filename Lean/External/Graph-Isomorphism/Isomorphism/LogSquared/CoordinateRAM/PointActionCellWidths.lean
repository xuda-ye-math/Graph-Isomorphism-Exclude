module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionAmbientUnits
public import Isomorphism.LogSquared.CoordinateRAM.PointActionQueries

@[expose] public section

/-! # Identify the width and basis of each branch of the slot order -/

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


abbrev width (x : C.activeSlots ⊕ C.otherSlots) := (slotCell C c main a x).1
abbrev basis (x : C.activeSlots ⊕ C.otherSlots) := (slotCell C c main a x).2

theorem line_width (x : C.activeSlots ⊕ C.otherSlots) (h : lineIndex C c main x) :
    width C c main a x = 1 := by
  simp only [width,slotCell,h,dite_true]

theorem surviving_cell (i : C.activeSlots) (he : (Native.refined C c main).rows i = none) :
    slotCell C c main a (.inl i) =
    ⟨_,(activeBasis C c main a i).map (Native.identify C i c main a he).symm⟩ := by
  have h : ¬lineIndex C c main (.inl i) := not_not.mpr he
  simp only [slotCell,h,dite_false]

theorem old_width (i : C.activeSlots) (he : (Native.refined C c main).rows i = none) :
    width C c main a (.inl i) = activeWidth C c main a i :=
  congrArg Sigma.fst (surviving_cell C c main a i he)

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
