module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameConnector
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameNavigate

@[expose] public section

/-! # Use the native route for both the address and the permutation -/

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

open PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (cut : PermList Γ (fun b => cutRows (y b) (i b)))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)))
    (p : ∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)))

include h hi cut hx in
theorem nativeTravel :
    TensorEntry.Address (fun b => (tensorGrid (y b) (i b) (g b)).hl) Γ
      (fun b => routeTarget (y b) (i b) (g b) (x b) (p b)) ∧
    Scan.Table Γ (fun b => rowAct (y b) (i b) (routeElement (y b) (i b) (g b) (x b) (p b))) := by
  obtain ⟨k,t⟩ := travelKnown h i hi cut g x hx p
  constructor
  · apply Num.congr k
    intro b
    with_reducible_and_instances
      exact (slot_index (y b) (i b) (g b) (routeTarget (y b) (i b) (g b) (x b) (p b))).symm
  · change Scan.Table Γ (fun b => (y b).act (routeElement (y b) (i b) (g b) (x b) (p b)).val)
    dsimp only [travel,drive,routeElement,routeBlock,Tape.returnTo,scanned] at t ⊢
    with_reducible_and_instances exact t

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
