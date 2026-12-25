module

public import Isomorphism.LogSquared.CoordinateRAM.UnitaryFrom

@[expose] public section

/-! # Install the unitary matrix search on the selected field involution -/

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
open GI.RAM.First.Quartic.Inflation.Affine
open ModelPlay

open _root_.CFSG.Open GI.LogSquared.Classical.Twist.Data

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ i, (y i).D.activeSlots) (ha : Spectral.At Γ (fun i => (y i).D.activeRows) a)
    (f : ∀ i, refineSlot (y i).D (a i) = true)
include h ha

theorem unitaryResult (tag : ∀ i, (chosenAnswer (y i).D (a i) (f i)).2 = .su) :
    TensorPlay.PairedList Γ (fun i => (y i).D.scalarBasis)
      (fun i => SlotFrame.display (y i).D (a i))
      (fun i => (selectedLines (y i).D (a i) (y i).covers (y i).main (f i)).val) := by

  let j := fun i => (chosenAnswer (y i).D (a i) (f i)).1
  let B := fun i => Format.ofTrial (j i)
  let k := fun i => (j i).val.m
  let q := fun i => (j i).val.p ^ ((j i).val.a / 2)
  have w : Space Γ B k := trialSpace h a ha f
  have v : CoordinateTable Γ B k (fun i => su (B i) (k i) (q i))
      (fun i => unitaryMap (B i) (k i) (q i)) :=
    MatrixPlay.unitaryTable w (fun i => (j i).fits.1)
  have hk (i) : 0 < k i := lt_of_lt_of_le (by decide) (j i).fits.1
  refine unitaryFrom h a ha f B k q v hk ?_
  intro i
  dsimp only [k,q,B,j]
  exact (isometrySource (y i) (a i) (f i)).2 (tag i)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
