module

public import Isomorphism.LogSquared.CoordinateRAM.Marker
public import Isomorphism.LogSquared.CoordinateRAM.PairedCases

@[expose] public section

/-! # Split only after reading both family bits of the actual successful trial -/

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


def FamilyRead (d l : Bool) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    (∀ b, TensorPlay.firstBit (markAt (y b) (a b) (f b)) = d) →
    (∀ b, TensorPlay.nextBit (markAt (y b) (a b) (f b)) = l) →
    TensorPlay.PairedList Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.display (y b).D (a b))
      (fun b => (selectedLines (y b).D (a b) (y b).covers (y b).main (f b)).val)

theorem familyDispatch (ways : ∀ d l, FamilyRead d l) : SelectedRead := by
  intro α Γ y h a ha f
  apply TensorPlay.pairedCases (readTrial h a ha f).2
  intro d l β Δ e u hd hl
  exact ways d l _ (h.pull _ u) (fun z => a (e z)) (ha.weaken u)
    (fun z => f (e z)) hd hl

theorem recover_families (linear : FamilyRead false false) (symplectic : FamilyRead false true)
    (unitary : FamilyRead true false) (quadratic : FamilyRead true true) (fixed : FixedVisible) :
    Renders := by
  refine recover_selected (familyDispatch ?_) fixed
  intro d l
  cases d <;> cases l
  · exact linear
  · exact symplectic
  · exact unitary
  · exact quadratic

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
