module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionReadWidth

@[expose] public section

/-! # Split an address at the end of the active prefix -/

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



open JobTape

theorem slotPrefix (y : ChiefJob) (j : Fin (slotOrder y).length)
    (hj : j.val < y.D.activeRows.length) :
    (slotOrder y).get j = Sum.inl (y.D.activeRows.get ⟨j.val,hj⟩) := by
  change (slotOrder y)[j.val] = _
  simp [slotOrder,List.get_eq_getElem,List.getElem_append_left,hj]

theorem slotSuffix (y : ChiefJob) (j : Fin (slotOrder y).length)
    (hj : y.D.activeRows.length ≤ j.val) :
    ∃ b, (slotOrder y).get j = Sum.inr b := by
  have hm := j.isLt
  simp only [slotOrder,List.length_append,List.length_map] at hm
  refine ⟨y.D.lineSlots.get ⟨j.val - y.D.activeRows.length,by omega⟩,?_⟩
  change (slotOrder y)[j.val] = _
  simp [slotOrder,List.get_eq_getElem,List.getElem_append_right,hj]

theorem scalarSuffix (y : ChiefJob) (i : Index y) (j : Fin (slotOrder y).length)
    (hj : y.D.activeRows.length ≤ j.val) :
    Radices y i ((slotOrder y).get j) = 1 := by
  obtain ⟨b,hb⟩ := slotSuffix y j hj
  rw [hb]
  exact Tape.line_width y.D y.covers y.main (atRow y i) (.inr b) trivial

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
