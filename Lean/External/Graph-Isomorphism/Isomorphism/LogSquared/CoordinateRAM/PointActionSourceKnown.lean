module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSourceAt

@[expose] public section

/-! # Read the destination of any moving position from the projected permutation -/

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

variable (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g)

include h hi hx hg in
theorem movableSource (p : ∀ b, MovesHere (y b) (i b) (x b)) :
    SlotKnown Γ y (fun b => sourceAt (y b) (i b) (g b) (x b)) := by
  let t := fun b => sourceMoves (y b) (i b) (g b) (x b) (p b)
  let z := fun b => (t b).choose
  have hz : ∀ b, MovesHere (y b) (i b) (z b) := fun b => (t b).choose_spec.choose
  have he := fun b => (t b).choose_spec.choose_spec
  have k := (boardSlot h i hi x p).mpr hx
  have m := hg.read.forward _ k
  have u : SlotKnown Γ y z := (boardSlot h i hi z hz).mp
    (Num.congr m fun b => congrArg (fun a => ((ambientBoard (y b) (i b)).numberAt a).val)
      (he b).1)
  exact Num.congr u fun b => congrArg (fun a => ((slotOrder_spec (y b)).orderEquiv.symm a).val)
    (he b).2.symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
