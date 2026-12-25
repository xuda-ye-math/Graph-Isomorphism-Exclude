module

public import GIMachine.Quartic.Solvable.Inspect.Abelian

@[expose] public section

/-!
# Indexing the ordered primitive labels

The reducedness test is evaluated before enumerating labels. Every
later cardinality and row query refers to the same ordered list.
-/

namespace GI.RAM.First.Quartic.Inflation.Solvable.Data

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)
    [∀ i, IsMulCommutative (F i).ops]

include h

theorem reduced : Num Γ (fun i => bit (reducedTest (F i).opData = true)) := by
  apply h.orderedOperators.reduced.congr
  intro i
  cases reducedTest (F i).opData <;> simp [bit]

variable [∀ i, Finite (F i).ops] [∀ i, DecidableEq (F i).ops] [∀ i, IsReduced (F i).ops]

theorem labelAt (j : ∀ i, Fin (F i).pieces.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => Elimination.row (F i).opData.tests ((F i).pieces.get (j i)).val) := by
  have w := Elimination.row_at (p := fun i => (F i).p) (V := fun i => (F i).ops)
    (cs := fun i => (F i).opData.tests) (xs := fun i => (F i).pieces.map Subtype.val)
    (i := fun i => ⟨(j i).val, by rw [List.length_map]; exact (j i).isLt⟩)
    h.opWidth h.orderedOperators.labels hj
  apply w.congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map]

variable [∀ i, Fintype (Label (F i).ops)]

theorem fewLabels : Num Γ (fun i => bit (Fintype.card (Label (F i).ops) ≤ 1)) := by
  apply (bit_isZero (h.orderedOperators.cardinal.sub (Num.const Γ 1))).congr
  intro i
  rw [Nat.sub_eq_zero_iff_le]

theorem firstPart (hm : ∀ i, 1 < Fintype.card (Label (F i).ops)) :
    Word Γ (fun i => (F i).rows ((F i).N.partRows ((F i).pieces.head
      (labels_nonempty _ (labels_full (F i).opData) (hm i))))) := by
  let j : ∀ i, Fin (F i).pieces.length := fun i =>
    ⟨0, by rw [Frame.pieces,GI.RAM.Quartic.Inspect.size]; exact Nat.zero_lt_of_lt (hm i)⟩
  have w := h.opImages (fun i => ((F i).pieces.get (j i)).val) (h.labelAt j (Num.const Γ 0))
  apply w.congr
  intro i
  simp only [List.head_eq_getElem,List.get_eq_getElem]
  rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Data
