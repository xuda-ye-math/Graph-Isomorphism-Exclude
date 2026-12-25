module

public import GIE.Directions.Corner
public import GIE.Positions.Row

@[expose] public section

/-! # From an alternating shift to the prime-field ambient projection -/

noncomputable section
namespace GIE.Directions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical

open scoped Root
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.Inflation.Affine GI.RAM.First.Labels
open GI.LogSquared GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.LogSquared.Coordinates.Native
open GIE.Positions
variable {α : Type} {Γ : Context α} {x : α → Root}

variable {z : α → AlternatingRow}

theorem answer (h : AlternatingRow.Access Γ z) :
    Word Γ (fun i => Elimination.row (z i).dual.c.tests (Choice.form (z i))) := by
  have d := ShortDual.SlotInput.read (fun i => (z i).dual) h.dualInput
  have w : Word Γ (fun i => (z i).dual.answer) := d.choose.put.append
    ((d.solution (fun i => (z i).dual.chosen) d.choose).drop (Num.const _ 1))
  have t := w.congr (fun i => (z i).dual.answer_spec.choose_spec.2)
  exact (readNat t).2

theorem embedded (h : AlternatingRow.Access Γ z) :
    Word Γ (fun i => (z i).root.endRow (SlotFrame.rep (z i).root.chief (z i).a
      (Choice.matrix (z i)))) := by
  let L := Root.layers (z := fun i => (z i).root) h.word
  let j := fun i => (z i).a
  let _ : ∀ i, Nontrivial ((z i).root.chief.movingSpace (j i)) :=
    fun i => SlotFrame.positive (z i).root.chief (j i)
  have f : TensorPlay.Entries Γ (fun i => (z i).root.basis) (fun i => (z i).axes)
      (fun i => Choice.form (z i)) := entries (f := fun i => Choice.form (z i)) (b := fun i => (z i).axes) h.base (answer h)
  have t := corner (slotRing L j h.selected) (slotDim L j h.selected)
    (slotSpace L j h.selected) (fun i => SlotFrame.column (z i).root.chief (j i))
    (fun i => Choice.first (z i)) (Num.const Γ 0) (fun i => Choice.form (z i)) (@f)
  exact slotPush L j h.selected (fun i => Choice.matrix (z i)) t

end GIE.Directions
