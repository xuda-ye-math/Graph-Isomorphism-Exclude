module

public import Isomorphism.SingleExponential.Chief.Mixed.Cells

@[expose] public section

/-!
# Reading one cell from the completed child replies
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

open Archive

namespace Entries

variable {α : Type} {Γ : Context α} {x : α → Job} {mail : Job → Bits}
    (h : Entries Γ x mail) (answers : Records Γ Job.answer (fun b => (x b).children))

include h answers

theorem selected (i j : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val))
    (hj : Num Γ (fun b => (j b).val)) :
    Records Γ Job.answer (fun b => (x b).calls (i b) (j b)) := by
  have all : Records Γ Job.answer (full (fun b => (x b).rowCalls)) :=
    answers.congr fun b => (x b).grid_calls
  have r := divide_at (fun b => (x b).rowCalls) h.rows all i hi
  exact divide_at (fun b => (x b).calls (i b)) (h.columns i hi) r j hj

theorem fetch (i j : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val))
    (hj : Num Γ (fun b => (j b).val)) :
    Word Γ (fun b => Pullback.reply (x b).act ((x b).cells (i b) (j b))) := by
  have g := (h.entry (Δ := Γ) id id (fun _ _ => rfl) i j hi hj).2
    (h.selected answers i j hi hj)
  exact g.congr fun b => congrArg (Pullback.reply (x b).act)
    ((x b).entry_value (i b) (j b)).symm

theorem read : Readable Γ x := by
  intro β Δ e k he
  exact (h.pull e k he).fetch (answers.pull e k he)

end Entries
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential


