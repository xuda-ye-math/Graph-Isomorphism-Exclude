module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionBlockSlots

@[expose] public section

/-! # Recover an active slot address from its prefix in the whole slot list -/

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
open GI.Vector.Coordinates.Decompose.Effective

theorem activeFromSlot {y : α → ChiefJob} (a : ∀ b, (y b).D.activeSlots)
    (ha : SlotKnown Γ y (fun b => Sum.inl (a b))) :
    Spectral.At Γ (fun b => (y b).D.activeRows) a := by
  choose j hj using fun b => List.mem_iff_get.mp
    ((y b).D.activeRows_spec.full (a b))
  refine ⟨j,Num.congr ha ?_,hj⟩
  intro b
  let t : Fin (slotOrder (y b)).length := ⟨(j b).val,by
    simp only [slotOrder,List.length_append,List.length_map]
    exact lt_of_lt_of_le (j b).isLt (Nat.le_add_right _ _)⟩
  have he : (slotOrder_spec (y b)).orderEquiv t = Sum.inl (a b) :=
    (SampleChart.slotPrefix (y b) t (j b).isLt).trans (congrArg Sum.inl (hj b))
  exact congrArg Fin.val ((slotOrder_spec (y b)).orderEquiv.eq_symm_apply.mpr he).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
