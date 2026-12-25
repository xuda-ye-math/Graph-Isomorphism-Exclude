module

public import GIReduce.Abelian.Preliminary.Cover.Chart

@[expose] public section

/-!
# Numbering chart rows from their recorded positions

A repeated row takes its first occurrence. On the injective lists used
by the ordinary charts this is the position in the original packet.
Cardinality is used only to cast an ordinal without moving it.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

variable {H Q I : Type} [Group H] [Group Q] [DecidableEq I]
    {n : ℕ} (C : Chart H Q I n)

def orderedRows := C.rows.reverse.dedup.reverse

theorem orderedRows_full (i : I) : i ∈ C.orderedRows := by
  simpa only [orderedRows,List.mem_reverse,List.mem_dedup] using C.complete i

theorem orderedRows_nodup : C.orderedRows.Nodup :=
  List.nodup_reverse.mpr (List.nodup_dedup _)

theorem orderedRows_eq (h : C.rows.Nodup) : C.orderedRows = C.rows := by
  rw [orderedRows, List.dedup_eq_self.mpr (List.nodup_reverse.mpr h),List.reverse_reverse]

def orderedIndex : I ≃ Fin C.orderedRows.length where
  toFun i := ⟨_,List.idxOf_lt_length_of_mem (C.orderedRows_full i)⟩
  invFun j := C.orderedRows.get j
  left_inv i := List.idxOf_get (List.idxOf_lt_length_of_mem (C.orderedRows_full i))
  right_inv j := Fin.ext (List.get_idxOf C.orderedRows_nodup j)

variable [Fintype I]

theorem rowCount : C.orderedRows.length = Fintype.card I := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr C.orderedIndex).symm

def rowNumber : I ≃ Fin (Fintype.card I) :=
  C.orderedIndex.trans (finCongr C.rowCount)

theorem rowNumber_val (i : I) : (C.rowNumber i).val = C.orderedRows.idxOf i := rfl

theorem rowNumber_get (h : C.rows.Nodup) (i : I) :
    (C.rowNumber i).val = C.rows.idxOf i := by
  rw [C.rowNumber_val,C.orderedRows_eq h]

end GI.Abelian.Preliminary.Cover.Chart
