module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutComparison

@[expose] public section

/-! # Transfer the letter comparison to numbered positions on the selected board -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


open GI.RAM.Quartic
open GI.Position.Equalizer
namespace Branch
variable {b : α → Branch}

def CompareLetters (Γ : Formula.Context α) (b : α → Branch) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x z : ∀ i, (b (e i)).z.Row,
      Site Δ (fun i => (b (e i)).z) x → Site Δ (fun i => (b (e i)).z) z →
      (∀ i, (b (e i)).z.tag (z i) ≠ 0) →
      Num Δ (fun i => bit ((b (e i)).z.tag (x i) ≠ 0 ∧
        (b (e i)).z.origin (x i) = (b (e i)).z.origin (z i) ∧
        (b (e i)).z.shade (x i) = (b (e i)).z.shade (z i)))

set_option maxHeartbeats 750000 in
theorem colors (h : Selected Γ b) (compare : CompareLetters Γ b) :
    PointBoard.CutRow.Colors Γ (fun i => (b i).board) where
  marked := by
    intro β Δ e inc k hk
    have c := h.pull inc
    have u := c.read (fun z => (b (e z)).board.siteAt (k z)) hk
    apply (bit_not (bit_isZero u.tag)).congr
    intro z
    exact congrArg bit (propext ((b (e z)).letter_tag
      ((b (e z)).position ((b (e z)).board.siteAt (k z)))).symm)
  same := by
    intro β Δ e inc j k hj hk hl
    have c := h.pull inc
    have u := c.read (fun z => (b (e z)).board.siteAt (j z)) hj
    have v := c.read (fun z => (b (e z)).board.siteAt (k z)) hk
    let f := fun (a : ∀ z, (b (e z)).board.Place) z =>
      (b (e z)).position ((b (e z)).board.siteAt (a z))
    have t := compare inc
      (f j) (f k) u v (fun z =>
        ((b (e z)).letter_tag (f k z)).mp (hl z))
    exact t.congr fun z => congrArg bit (propext
      ((b (e z)).letter_eq (f j z) (f k z) (hl z)).symm)

end Branch

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
