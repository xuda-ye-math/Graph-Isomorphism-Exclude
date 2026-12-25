module

public import Isomorphism.LogSquared.CoordinateRAM.FamilyTests

@[expose] public section

/-! # Install the symplectic matrix search on the selected even dimension -/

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

theorem symplecticResult (tag : ∀ i, (chosenAnswer (y i).D (a i) (f i)).2 = .sp) :
    TensorPlay.PairedList Γ (fun i => (y i).D.scalarBasis)
      (fun i => SlotFrame.display (y i).D (a i))
      (fun i => (selectedLines (y i).D (a i) (y i).covers (y i).main (f i)).val) := by
  let C := fun i => (y i).D
  let main := fun i => (y i).main
  let j := fun i => (chosenAnswer (C i) (a i) (f i)).1
  let B := fun i => Format.ofTrial (j i)
  let _ : ∀ i, Fintype (B i).K := fun i => Recognized.fieldList (B i)
  have plain := fun i => ((refine_iff (C i) (a i)).mp (f i)).1
  have size := slotDim (layers h) a ha
  have pos (i) : 0 < SlotFrame.size (C i) (a i) := by
    rw [SlotFrame.size,SlotFrame.dim]
    exact lt_of_lt_of_le (by decide) ((C i).refinement_degree (a i)).1

  let k := fun i => (j i).val.m / 2
  let I := fun i => Fin (k i) ⊕ Fin (k i)
  let o := fun i => finSumFinEquiv (m := k i) (n := k i)
  have w : Space Γ B (fun i => (j i).val.m) := trialSpace h a ha f
  have v : CoordinateTable Γ B (fun i => k i + k i) (fun i => sp (B i) (k i))
      (fun i => symplecticMap (B i) (k i)) :=
    MatrixPlay.symplecticTable w (fun i => (j i).fits.1)
  have hk (i) : 0 < k i := by unfold k; have := (j i).fits.1; omega
  have test := MatrixPlay.spTests (B := B) (k := k) hk size pos v
  let _ : ∀ i, MulAction (sp (B i) (k i)).G (I i → (B i).K) :=
    fun i => inferInstanceAs (MulAction (StatedSp (k i) (B i).K) (I i → (B i).K))
  have src : ∀ z, let _ := (C z).factorEq (a z)
      let _ := (C z).fieldEquality
      Recognized.SpSource ((C z).movingAut_full (a z)) (sourceLists (C z) (a z) (main z))
        (table (C z) (a z)).all (SlotFrame.display (C z) (a z)) (B z) (k z)
        (selectedLines (C z) (a z) (y z).covers (main z) (f z)).val :=
    fun i => (isometrySource (y i) (a i) (f i)).1 (tag i)
  refine certifiedResult (B := B) (n := fun i => k i + k i)
    (D := fun i => sp (B i) (k i)) (R := fun i => symplecticMap (B i) (k i))
    (A := fun i => I i → (B i).K)
    (l := fun i => Readout.rows (B i).table (o i))
    (t := fun i => (selectedLines (C i) (a i) (y i).covers (main i) (f i)).val)
    (layers h) a ha main h.scale plain v ?_ ?_ ?_
  · intro i
    exact src i
  · exact test.1
  intro β Δ e inc x r hx hr
  exact test.2 e inc x r hx hr

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
