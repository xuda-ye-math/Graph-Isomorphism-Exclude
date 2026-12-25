module

public import Isomorphism.LogSquared.CoordinateRAM.FamilyTests

@[expose] public section

/-! # Read the unitary result for a displayed field and its Frobenius exponent -/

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

theorem unitaryFrom (B : α → Format) (k q : α → ℕ)
    (v : CoordinateTable Γ B k (fun i => su (B i) (k i) (q i))
      (fun i => unitaryMap (B i) (k i) (q i))) (hk : ∀ i, 0 < k i)
    (src : ∀ z, let _ := (y z).D.factorEq (a z)
      let _ := (y z).D.fieldEquality
      Recognized.SuSource ((y z).D.movingAut_full (a z)) (sourceLists (y z).D (a z) (y z).main)
        (table (y z).D (a z)).all (SlotFrame.display (y z).D (a z)) (B z) (k z) (q z)
        (selectedLines (y z).D (a z) (y z).covers (y z).main (f z)).val) :
    TensorPlay.PairedList Γ (fun i => (y i).D.scalarBasis)
      (fun i => SlotFrame.display (y i).D (a i))
      (fun i => (selectedLines (y i).D (a i) (y i).covers (y i).main (f i)).val) := by
  let C := fun i => (y i).D
  let main := fun i => (y i).main
  let _ : ∀ i, Fintype (B i).K := fun i => Recognized.fieldList (B i)
  have plain := fun i => ((refine_iff (C i) (a i)).mp (f i)).1
  have size := slotDim (layers h) a ha
  have pos (i) : 0 < SlotFrame.size (C i) (a i) := by
    rw [SlotFrame.size,SlotFrame.dim]
    exact lt_of_lt_of_le (by decide) ((C i).refinement_degree (a i)).1

  let I := fun i => Fin (k i)
  let o := fun i => Equiv.refl (I i)
  have test := MatrixPlay.suTests (B := B) (k := k) (q := q) hk size pos v
  let _ : ∀ i, MulAction (su (B i) (k i) (q i)).G (I i → (B i).K) :=
    fun i => inferInstanceAs (MulAction (StatedSU (k i) (q i) (B i).K) (I i → (B i).K))
  refine certifiedResult (B := B) (n := k)
    (D := fun i => su (B i) (k i) (q i)) (R := fun i => unitaryMap (B i) (k i) (q i))
    (A := fun i => I i → (B i).K)
    (l := fun i => Readout.rows (B i).table (o i))
    (t := fun i => (selectedLines (C i) (a i) (y i).covers (main i) (f i)).val)
    (layers h) a ha main h.scale plain v ?_ ?_ ?_
  · intro i
    have vsrc := src i
    dsimp only [Recognized.SuSource] at vsrc
    exact vsrc
  · exact test.1
  intro β Δ e inc x r hx hr
  exact test.2 e inc x r hx hr

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
