module

public import Isomorphism.LogSquared.CoordinateRAM.AxisTables

@[expose] public section

/-! # Read the covector associated to the last digit in representative coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y) (i : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val))

variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

theorem readSelectedLines : SelectedRead := by
  refine familyDispatch ?_
  intro d l
  cases d <;> cases l
  · exact linearFamily
  · exact symplecticFamily
  · exact unitaryFamily
  · exact quadraticFamily

abbrev baseAt (z : ChiefJob) (k : z.D.activeSlots) :=
  SlotFrame.tensorBasis z.D (Physical.first z.D k)

abbrev axisCount (z : ChiefJob) (k : z.D.activeSlots) :=
  SlotFrame.extent z.D (Physical.first z.D k)

include h ha in
theorem axisCount_num : Num Γ (fun b => axisCount (y b) (a b)) :=
  extent (layers h) _ (orbitData (layers h) a ha).1

open Module GI.Vector.Coordinates

include h hi ha in
theorem extraCovector (hf : ∀ b, refineSlot (y b).D (Physical.first (y b).D (a b)) = true) :
    ∃ x : ∀ b, Dual (y b).N.powerBase.K
        (GI.Vector.Affine.Frame.FourthPower.Space (y b).N.powerBase.K
          ((y b).D.movingSpace (Physical.first (y b).D (a b)))),
      TensorPlay.Entries Γ (fun b => (y b).D.scalarBasis) (fun b => baseAt (y b) (a b)) x ∧
      (∀ b, x b ≠ 0) ∧
      ∀ b T, PreservesQuotient (x b) T →
        Preserves (y b) (i b) (a b) (Physical.bringBack (y b).D (a b) T) := by
  choose j hj hn valid using fun b =>
    Physical.extraProjector (y b).D (y b).covers (y b).main (i b) (a b) (hf b)
  refine ⟨fun b => Physical.extraForm (y b).D (y b).covers (y b).main (a b) (hf b) (j b),
    ?_,hn,valid⟩
  have num : Num Γ (fun b => (j b).val) :=
    (extraDigit h (chartWidths h) i hi a ha).congr fun b => (hj b).symm
  exact @entriesOfRead readSelectedLines α Γ y h (fun b => Physical.first (y b).D (a b))
    (orbitData (layers h) a ha).1 hf j num

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
