module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSlotGet

@[expose] public section

/-! # Recover all mixed radices in the physical slot order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



open JobTape GI.RAM.First.Quartic.Inflation.Affine.Mixed

include h hi in
theorem slotWidths (read : ReadsOldWidths) :
    Radix.Entries (Γ := Γ) (fun b => Radices (y b) (i b)) (fun b => slotOrder (y b)) := by
  intro β Δ e inc j hj
  have hh := h.pull e inc
  let P := fun z => (y (e z)).D.activeRows.length ≤ (j z).val
  apply cases_word (P := P) (Selector.leBit (layers hh).activeLength hj)
  · apply (Num.const _ 1).congr
    intro z
    exact (scalarSuffix (y (e z.val)) (i (e z.val)) (j z.val) z.property).symm
  let f := @Subtype.val β (fun z => ¬P z)
  have hf : Inclusion Δ (Δ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  let u := fun z => e (f z)
  let idx := fun z => (⟨(j (f z)).val,not_le.mp z.property⟩ : Fin (y (u z)).D.activeRows.length)
  have ht := activeWidth (hh.pull f hf) (fun z => i (u z)) ((hi.weaken inc).reindex f)
    (fun z => (y (u z)).D.activeRows.get (idx z)) ⟨idx,hj.reindex f,fun _ => rfl⟩ read
  apply Num.congr ht
  intro z
  exact congrArg (Radices (y (u z)) (i (u z)))
    (slotPrefix (y (u z)) (j (f z)) (not_le.mp z.property)).symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
