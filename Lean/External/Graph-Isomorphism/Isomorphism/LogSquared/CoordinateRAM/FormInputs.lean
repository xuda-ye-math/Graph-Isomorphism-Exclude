module

public import Isomorphism.LogSquared.CoordinateRAM.Minor
public import Isomorphism.LogSquared.CoordinateRAM.DecideMinor
public import Isomorphism.LogSquared.CoordinateRAM.TensorAction
public import GIReduce.LogSquared.Coordinates.ReadableMinor

@[expose] public section

/-! # Readable inputs to the stationary form comparison -/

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


def FormEntries : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∀ f : ∀ b, refineSlot (y b).D (a b) = true,
    ∀ i : ∀ b, Fin (formCount (y b) (a b) (f b)), Num Γ (fun b => (i b).val) →
    TensorPlay.Entries Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.tensorBasis (y b).D (a b))
      (fun b => Physical.trialForm (y b).D (y b).covers (y b).main (a b) (f b) (i b))

set_option maxHeartbeats 350000 in
theorem tensorLift (y : α → ChiefJob) (h : ChartData Γ y)
    (a : ∀ b, (y b).D.activeSlots) (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (g : ∀ b, (y b).D.slotFix (a b)) (hg : Scan.Table Γ (fun b => (y b).act (g b).val)) :
    TensorPlay.Read (Γ.bindFin (fun z => SlotFrame.extent (y z).D (a z)))
      (fun z => (y z.1).D.scalarBasis)
      (fun z => SlotFrame.tensorBasis (y z.1).D (a z.1))
      (fun z => SlotFrame.moved (y z.1).D (a z.1) (g z.1)) := by
  let k := fun z => SlotFrame.extent (y z).D (a z)
  exact tensorAction ((layers h).liftFin k) (fun z => a z.1) (ha.liftFin k)
    (fun z => g z.1) (Word.liftFin hg k)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
