module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMobileBit

@[expose] public section

/-! # Identify position readability on the whole moving subset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
variable (x : ∀ b, Slot (y b)) (hx : SlotKnown Γ y x)

abbrev movableIndex (y : ChiefJob) (i : Index y) (x : Slot y)
    (hx : Native.movable y.D y.covers y.main (atRow y i) x) : Block y i :=
  Native.number y.D y.covers y.main (atRow y i) ⟨x,hx⟩

variable (p : ∀ b, Native.movable (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (x b))

include h hi in
theorem boardSlot :
    Known Γ (fun b => ambientBoard (y b) (i b))
      (fun b => siteOf (y b) (i b) (movableIndex (y b) (i b) (x b) (p b))) ↔
      SlotKnown Γ y x := by
  let a := fun b => movableIndex (y b) (i b) (x b) (p b)
  have he : (fun b => slotOf (y b) (i b) (a b)) = x :=
    funext fun b => Native.number_place (y b).D (y b).covers (y b).main
      (atRow (y b) (i b)) ⟨x b,p b⟩
  exact (blockNumbers i a).trans ((show Spectral.At Γ (fun b => addresses (y b) (i b)) a ↔
    SlotKnown Γ y (fun b => slotOf (y b) (i b) (a b)) from
      ⟨slotFromBlock h i hi a,blockFromSlot h i hi a⟩).trans
        (iff_of_eq (congrArg (SlotKnown Γ y) he)))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
