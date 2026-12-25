module

public import Isomorphism.LogSquared.BoardRAM.Motion
public import Isomorphism.LogSquared.BoardRAM.System

@[expose] public section

/-! # Compute the selected anchor and compare the orbits of two marks -/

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
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem position_system :
    Orbits.Known Γ (fun i => positionsOf (x i) (h.mask i)) := by
  apply orbits h (fun i => Boards.positions (sys (x i))) (slot_table h).size
  intro β Δ f k g hg
  exact (slot_action (pull h k) g hg).congr (fun i => by
    simp only [Boards.positions,RightAction.toPerm_ofPerm])

theorem mark_system :
    Orbits.Known Γ (fun i => lettersOf (x i) (h.mask i)) := by
  apply orbits h (fun i => Boards.action (sys (x i))) (point_table h).size
  intro β Δ f k g hg
  exact (point_action (pull h k) g hg).congr (fun i => by
    simp only [Boards.action,RightAction.toPerm_ofPerm])

theorem base (p : ∀ i, Slots (x i))
    (hp : Num Γ (fun i => (slotNumber (sys (x i)) (p i)).val)) :
    Num Γ (fun i => (slotNumber (sys (x i)) (anchor (sys (x i)) (p i))).val) := by
  have u := position_system h
  have hl := u.parent (fun i => slotNumber (sys (x i)) (p i)) hp
  apply (u.child (fun i => Boards.label (sys (x i)) (p i)) hl).congr
  intro i
  rw [Boards.anchor,Equiv.apply_symm_apply]
  rfl

theorem together (p q : ∀ i, Points (x i))
    (hp : Num Γ (fun i => (pointNumber (sys (x i)) (p i)).val))
    (hq : Num Γ (fun i => (pointNumber (sys (x i)) (q i)).val)) :
    Num Γ (fun i => bit (Same (sys (x i)) (p i) (q i))) :=
  ((mark_system h).equal (fun i => pointNumber (sys (x i)) (p i))
    (fun i => pointNumber (sys (x i)) (q i)) hp hq).congr (fun i =>
      congrArg bit (propext (same_iff (x i) (h.mask i) (p i) (q i)).symm))

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
