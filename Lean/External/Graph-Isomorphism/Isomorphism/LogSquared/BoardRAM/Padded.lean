module

public import Isomorphism.LogSquared.BoardRAM.Carry

@[expose] public section

/-! # Move marks in the retained prefix and leave all padding fixed -/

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

namespace Read
variable {x : α → Layer} (h : Control Γ x)
include h

theorem pad (g : ∀ i, (x i).X.H) (hg : Scan.Table Γ (fun i => (x i).X.cover (g i)))
    (a : ∀ i, (x i).X.I) (ha : Num Γ (fun i => (x i).X.code (a i)))
    (k : ∀ i, Fin (Boards.width (sys (x i)))) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (Boards.stretch (sys (x i)) (g i) (a i) _ rfl (k i)).val) := by
  let P := fun i => (k i).val < count (sys (x i)) (a i)
  have hp : Num Γ (fun i => bit (P i)) := by
    apply (bit_not (bit_eq_num ((size h a ha).sub hk) (Num.const Γ 0))).congr
    intro i
    simp only [P,Nat.sub_eq_zero_iff_le,not_le]
  refine cases_word hp ?_ ?_
  · let e := @Subtype.val α P
    have hx := row_letter (h.reindex e) (fun z => g z.1) (hg.reindex e)
      (fun z => a z.1) (ha.reindex e) (fun z => ⟨(k z.1).val,z.2⟩) (hk.reindex e)
    apply Word.congr hx.ones
    intro z
    dsimp only
    rw [Boards.stretch,dite_eq_left z.property]
    rfl
  let e := @Subtype.val α (fun i => ¬ P i)
  apply Word.congr (hk.reindex e).ones
  intro z
  dsimp only
  rw [Boards.stretch,dite_eq_right z.property]
  rfl

end Read

end GI.LogSquared.Wide.Wire.ShortBoards
end
