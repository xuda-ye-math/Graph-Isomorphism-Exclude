module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBlockNumbers

@[expose] public section

/-! # Read the slot bearing a block through both of its addresses -/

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
    (a : ∀ b, Block (y b) (i b))

abbrev SlotKnown (Γ : Formula.Context α) (y : α → ChiefJob) (x : ∀ b, Slot (y b)) :=
  TensorEntry.Address (fun b => slotOrder_spec (y b)) Γ x

include h hi in
theorem slotFromBlock (ha : Spectral.At Γ (fun b => addresses (y b) (i b)) a) :
    SlotKnown Γ y (fun b => slotOf (y b) (i b) (a b)) := by
  have w := (selection h i hi).blockList.slot a ha
  obtain ⟨j,hj,he⟩ := w
  apply Num.congr (SampleChart.activeAddress y j hj)
  intro b
  exact congrArg (fun x => ((slotOrder_spec (y b)).orderEquiv.symm (Sum.inl x)).val) (he b)

include h hi in
theorem blockFromSlot (ha : SlotKnown Γ y (fun b => slotOf (y b) (i b) (a b))) :
    Spectral.At Γ (fun b => addresses (y b) (i b)) a := by
  apply (selection h i hi).blockList.locate
  choose j hj using fun b => List.mem_iff_get.mp
    ((y b).D.activeRows_spec.full (baseSlot (y b) (i b) (a b)))
  refine ⟨j,Num.congr ha ?_,hj⟩
  intro b
  let t : Fin (slotOrder (y b)).length := ⟨(j b).val,by
    simp only [slotOrder,List.length_append,List.length_map]
    exact lt_of_lt_of_le (j b).isLt (Nat.le_add_right _ _)⟩
  have he : (slotOrder_spec (y b)).orderEquiv t = slotOf (y b) (i b) (a b) :=
    (SampleChart.slotPrefix (y b) t (j b).isLt).trans (congrArg Sum.inl (hj b))
  exact congrArg Fin.val ((slotOrder_spec (y b)).orderEquiv.eq_symm_apply.mpr he).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
