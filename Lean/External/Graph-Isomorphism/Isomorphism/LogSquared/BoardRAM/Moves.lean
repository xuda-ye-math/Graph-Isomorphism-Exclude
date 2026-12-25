module

public import Isomorphism.LogSquared.BoardRAM.Numbers

@[expose] public section

/-! # Transport between the source and target board of a row -/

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
variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

variable (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
include hg

theorem target (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Num Γ (fun i => (x i).X.code ((x i).perm (g i) (a i))) := by
  have ix : Num Γ (fun i => ((x i).num (a i)).val) := by
    apply (ha.sub (Num.const Γ 1)).congr
    intro i
    rw [(x i).code,Nat.add_sub_cancel]
  exact (((h.row g hg).apply (j := fun i => (x i).num (a i)) ix).add
    (Num.const Γ 1)).congr (fun i => ((x i).target_code (g i) (a i)).symm)

theorem pass (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i))) :
    Heavy.PassData Γ (fun i => (x i).X.onKernel (h.mask i))
      (fun i => (x i).board (a i)) (fun i => (x i).board ((x i).perm (g i) (a i)))
      (fun i => (x i).pass (g i) (a i)) (fun i => (x i).X.cover (g i))
      (fun i => (x i).d) :=
  ⟨h.ready a ha,h.ready _ (target h g hg a ha),hg,fun i => (x i).conjugate (g i) (h.mask i) (a i)⟩

theorem move_slot (p : ∀ i, Slots (x i)) (ha : Num Γ (fun i => (x i).X.code (p i).1))
    (hb : Num Γ (fun i => (p i).2.val)) :
    Num Γ (fun i => ((slotNumber (sys (x i))) (slots (sys (x i)) (g i) (p i))).val) :=
  (slot_table h).number (fun i => slots (sys (x i)) (g i) (p i))
    (target h g hg (fun i => (p i).1) ha)
    ((pass h g hg (fun i => (p i).1) ha).move (fun i => (p i).2) hb)

theorem move_point (p : ∀ i, Points (x i)) (ha : Num Γ (fun i => (x i).X.code (p i).1))
    (hb : Num Γ (fun i => (((x i).board (p i).1).rank (p i).2).val)) :
    Num Γ (fun i => ((pointNumber (sys (x i))) (marks (sys (x i)) (g i) (p i))).val) := by
  apply (point_table h).number (fun i => marks (sys (x i)) (g i) (p i))
    (target h g hg (fun i => (p i).1) ha)
  have ht := (pass h g hg (fun i => (p i).1) ha).shift
    (fun i => ((x i).board (p i).1).rank (p i).2) hb
  apply ht.congr
  intro i
  erw [Equiv.symm_apply_apply]
  rfl

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
