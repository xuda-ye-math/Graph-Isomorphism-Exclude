module

public import Isomorphism.LogSquared.CoordinateRAM.TrialSeed
public import Isomorphism.LogSquared.CoordinateRAM.LinearStart

@[expose] public section

/-! # Display the selected trial space with the uncompressed factor order -/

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
open ModelPlay

variable (a : ∀ i, (y i).D.activeSlots)
    (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (f : ∀ i, refineSlot (y i).D (a i) = true)

include h ha
theorem trialSpace :
    Space Γ (fun i => Format.ofTrial (chosenAnswer (y i).D (a i) (f i)).1)
      (fun i => (chosenAnswer (y i).D (a i) (f i)).1.val.m) := by
  let d := fun i => (y i).D
  have plain := fun i => ((refine_iff (d i) (a i)).mp (f i)).1
  have hc := (smallView (layers h) a ha (fun i => (y i).main) h.scale plain).1
  have ht : Num Γ (fun i => (table (d i) (a i)).rows.length) :=
    hc.congr fun i => ((d i).moving_card (a i)).symm.trans (table (d i) (a i)).length.symm
  exact ModelPlay.space ht (fun i => (chosenAnswer (d i) (a i) (f i)).1)
    (ModelPlay.parse (readTrial h a ha f).1)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
