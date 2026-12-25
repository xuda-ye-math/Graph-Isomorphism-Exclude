module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameInputs
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRowReuse

@[expose] public section

/-! # Recover the input frame at the slot reached by the outer permutation -/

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

open FramePlay

theorem coherentPaths (y : ChiefJob) (i : Index y) : FramePlay.Coherent (paths y i) := by
  delta paths gridSlot Placed MovesHere tensorGrid ambientBoard id
  with_reducible_and_instances
    exact @Tape.rowReuse _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
      (Fintype.ofFinite _) _ (slots y) _ (slotOrder_spec y)

theorem knownOrigin {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g)
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b))) :
    SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b)
      ((tensorGrid (y b) (i b) (g b)).origin (x b))) := by
  have p := readSource h i hi (fun b => gridSlot (y b) (i b) (g b) (x b)) hx g hg
  apply Num.congr p
  intro b
  exact (source_index (y b) (i b) (g b) (x b)).symm.trans
    (slot_index (y b) (i b) (g b) _)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
