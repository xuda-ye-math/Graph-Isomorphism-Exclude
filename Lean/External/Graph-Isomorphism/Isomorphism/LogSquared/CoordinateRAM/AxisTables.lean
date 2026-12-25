module

public import Isomorphism.LogSquared.CoordinateRAM.CompressedBlock
public import Isomorphism.LogSquared.CoordinateRAM.RankTable
public import GIReduce.LogSquared.Coordinates.AxisTensor

@[expose] public section

/-! # Build the displayed fourth-power units from single-slot units -/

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


def ReadsFirstUnits : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ r s : ∀ b, Fin (SlotFrame.size (y b).D (Physical.first (y b).D (a b))),
    Num Γ (fun b => (r b).val) → Num Γ (fun b => (s b).val) →
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.ambientRows)
      (fun b => Physical.firstMatrix (y b).D (a b) (r b) (s b))

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

include h ha

theorem pairedUnits (read : ReadsFirstUnits)
    (r s : ∀ b, Fin (SlotFrame.width (y b).D (Physical.first (y b).D (a b))))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientRows ×ˢ (y b).N.ambientRows)
      (fun b => Physical.pairMatrix (y b).D (a b) (r b) (s b)) := by
  have m := slotDim (layers h) _ (orbitData (layers h) a ha).1
  obtain ⟨rr,rt⟩ := TensorPlay.halves m r hr
  obtain ⟨sr,st⟩ := TensorPlay.halves m s hs
  have n := h.data.ambientLength (fun b => (y b).D)
  exact Spectral.Table.tensor (h.data.scalarBasis (fun b => (y b).D)) n n
    (read y h a ha _ _ rr sr) (read y h a ha _ _ rt st)

theorem fourthUnits (read : ReadsFirstUnits)
    (r s : ∀ b, Fin (SlotFrame.extent (y b).D (Physical.first (y b).D (a b))))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => Physical.imageMap (y b).D (a b)
        (TensorIndex.axisUnit (SlotFrame.tensorBasis (y b).D (Physical.first (y b).D (a b)))
          (r b) (s b))) := by
  have m := slotDim (layers h) _ (orbitData (layers h) a ha).1
  obtain ⟨rr,rt⟩ := TensorPlay.halves (m.mul m) r hr
  obtain ⟨sr,st⟩ := TensorPlay.halves (m.mul m) s hs
  have n := h.data.ambientLength (fun b => (y b).D)
  have t := Spectral.productLength n n
  apply Word.congr (Spectral.Table.tensor (h.data.scalarBasis (fun b => (y b).D)) t t
    (pairedUnits h a ha read _ _ rr sr) (pairedUnits h a ha read _ _ rt st))
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.image_axis (y b).D (a b) (r b) (s b)).symm

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
