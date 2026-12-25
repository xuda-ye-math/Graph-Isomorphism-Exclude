module

public import Isomorphism.LogSquared.CoordinateRAM.MinorEntries
public import Isomorphism.LogSquared.CoordinateRAM.PairedGet

@[expose] public section

/-! # One ordered list interface for cardinality and action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)

open GI.RAM.First.Quartic.Inflation.Affine

def SelectedRead : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    TensorPlay.PairedList Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.display (y b).D (a b))
      (fun b => (selectedLines (y b).D (a b) (y b).covers (y b).main (f b)).val)

theorem countsOfRead (selected : SelectedRead) : LineCounts := by
  intro α Γ y h a ha f
  exact TensorPlay.PairedList.length (selected y h a ha f)

theorem entriesOfRead (selected : SelectedRead) : FormEntries := by
  intro α Γ y h a ha f i hi
  -- Keep the trailing context of Entries abstract, without forcing any recognition tables.
  exact @TensorPlay.PairedList.entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (selected y h a ha f) i hi

theorem recover_selected (selected : SelectedRead) (fixed : FixedVisible) :
    Renders := recover_entries (countsOfRead selected) (entriesOfRead selected) fixed

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
