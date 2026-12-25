module

public import Isomorphism.LogSquared.BoardRAM.Tags

@[expose] public section

/-! # Decode the row, the simple factor and the local alphabet index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ShortBoards
open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
set_option maxRecDepth 2600
set_option maxHeartbeats 650000

open GI.Quartic.Large.Linear.Jobs.ChartRAM
open GI.Abelian.Preliminary
open GI.LogSquared.Boards
open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables GI.Tables.Fixed GI.LogSquared.Feedback
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Height.Compute GI.Tables.Fixed.Recognition
open GI.RAM.Quartic.Aligned.Common
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

theorem Directory.Display.pair {D : α → Directory} (r : Directory.Display Γ D)
    (p : ∀ i, (D i).A) (hp : Num Γ (fun i => ((D i).rank (p i)).val)) :
    Num Γ (fun i => (D i).row (p i)) ∧ Num Γ (fun i => (D i).pos (p i)) := by
  have e := r.unpack (fun i => (D i).rank (p i)) hp
  simp only [Equiv.symm_apply_apply] at e
  exact e

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem slot_pair (a : ∀ i, Slots (x i))
    (ha : Num Γ (fun i => (slotNumber (sys (x i)) (a i)).val)) :
    Num Γ (fun i => (x i).X.code (a i).1) ∧ Num Γ (fun i => (a i).2.val) := by
  exact (slot_table h).pair a ha

theorem display (a : ∀ i, Slots (x i))
    (ha : Num Γ (fun i => (slotNumber (sys (x i)) (a i)).val)) :
    Catalogue.Display Γ (fun i => key (x i) (h.mask i) (a i)) := by
  obtain ⟨u,v⟩ := slot_pair h a ha
  exact (h.ready (fun i => (a i).1) u).data (fun i => (a i).2) v

theorem parent (p : ∀ i, Points (x i))
    (hp : Num Γ (fun i => (pointNumber (sys (x i)) (p i)).val)) :
    Num Γ (fun i => (slotNumber (sys (x i)) (place (p i))).val) := by
  obtain ⟨u,v⟩ := (point_table h).pair p hp
  have hs := ((h.ready (fun i => (p i).1) u).read
    (fun i => ((x i).board (p i).1).rank (p i).2) v).1
  apply (slot_table h).number (fun i => place (p i)) u
  apply hs.congr
  intro i
  erw [Equiv.symm_apply_apply]
  rfl

theorem marker (a : ∀ i, Slots (x i))
    (ha : Num Γ (fun i => (slotNumber (sys (x i)) (a i)).val))
    (hr : ∀ i, GI.Height.letters (Boards.Atom (a i)) < 9) :
    Num Γ (fun i => (pointNumber (sys (x i)) (seed (a i) (hr i))).val) := by
  obtain ⟨u,v⟩ := slot_pair h a ha
  have ht := tag_number h.mask a (display h a ha) hr
  exact (point_table h).number (fun i => seed (a i) (hr i)) u
    ((h.ready (fun i => (a i).1) u).rank (fun i => (seed (a i) (hr i)).2) v ht)

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
