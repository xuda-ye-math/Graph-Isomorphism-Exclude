module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionUnitCriterion

@[expose] public section

/-! # Request only the two visible digits at an active address -/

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

abbrev Radices (y : ChiefJob) (i : Index y) :=
  Tape.width y.D y.covers y.main (atRow y i)

abbrev DigitVector (y : ChiefJob) (i : Index y) :=
  ∀ x, Fin (Radices y i x)

def ReadsUnits : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ j k : ∀ b, DigitVector (y b) (i b),
      Num Γ (fun b => (j b (.inl (a b))).val) →
      Num Γ (fun b => (k b (.inl (a b))).val) →
    ∃ A : ∀ b, Physical.ActiveEnd (y b).D (a b),
      (∀ b, Tape.Implements (y b).D (y b).covers (y b).main (i b) (j b) (k b) (a b) (A b)) ∧
      BlockTable Γ (y := y) a A

theorem activeAddress (y : α → ChiefJob) (z : ∀ b, Fin (y b).D.activeRows.length)
    (hz : Num Γ (fun b => (z b).val)) :
    TensorEntry.Address (fun b => slotOrder_spec (y b)) Γ
      (fun b => Sum.inl ((y b).D.activeRows.get (z b))) := by
  apply hz.congr
  intro b
  let t : Fin (slotOrder (y b)).length := ⟨(z b).val, by
    simp only [slotOrder,List.length_append,List.length_map]
    exact lt_of_lt_of_le (z b).isLt (Nat.le_add_right _ _)⟩
  have he : (slotOrder_spec (y b)).orderEquiv t =
      Sum.inl ((y b).D.activeRows.get (z b)) := by
    change (slotOrder (y b)).get t = _
    simp [slotOrder, t, List.get_eq_getElem, List.getElem_append_left, (z b).isLt]
  exact congrArg Fin.val (((slotOrder_spec (y b)).orderEquiv.eq_symm_apply).mpr he)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
