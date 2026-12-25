module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridOne

@[expose] public section

/-! # Determine the scalar case from the actual slot address -/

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

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

theorem getScalar (u : ChiefJob) (j : Fin (slotOrder u).length)
    (hj : u.D.activeRows.length ≤ j.val) : ScalarSlot u ((slotOrder u).get j) := by
  obtain ⟨b,hb⟩ := SampleChart.slotSuffix u j hj
  rw [hb]
  exact trivial

include h in
theorem scalarBitAt (j : ∀ b, Fin (slotOrder (y b)).length) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (ScalarSlot (y b) ((slotOrder (y b)).get (j b)))) := by
  let P := fun b => (y b).D.activeRows.length ≤ (j b).val
  apply cases_word (P := P) (Selector.leBit (layers h).activeLength hj)
  · apply (Num.const _ 1).congr
    intro z
    exact (bit_true (getScalar (y z.val) (j z.val) z.property)).symm
  let f := @Subtype.val α (fun b => ¬P b)
  have hf : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  let idx := fun z => (⟨(j (f z)).val,not_le.mp z.property⟩ : Fin (y (f z)).D.activeRows.length)
  have ht := SampleChart.lineFlag (h.pull f hf) (fun z => (y (f z)).D.activeRows.get (idx z))
    ⟨idx,hj.reindex f,fun _ => rfl⟩
  apply ht.congr
  intro z
  exact congrArg (fun u => bit (ScalarSlot (y (f z)) u))
    (SampleChart.slotPrefix (y (f z)) (j (f z)) (not_le.mp z.property)).symm

include h hx in
theorem scalarBit : Num Γ (fun b => bit (ScalarSlot (y b) (x b))) := by
  apply (scalarBitAt h (fun b => (slotOrder_spec (y b)).orderEquiv.symm (x b)) hx).congr
  intro b
  exact congrArg (fun u => bit (ScalarSlot (y b) u))
    ((slotOrder_spec (y b)).orderEquiv.apply_symm_apply (x b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
