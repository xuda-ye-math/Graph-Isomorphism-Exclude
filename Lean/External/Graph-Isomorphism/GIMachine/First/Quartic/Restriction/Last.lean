module

public import GIMachine.First.Quartic.Restriction.Same

@[expose] public section

/-!
# Last occurrences of right cosets

The executable grouping rule keeps the last row for each equivalence
class. This criterion can be evaluated without a mutable list of classes.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

variable (N : Subgroup H)

def last (xs : List I) (i : Fin xs.length) :=
  decide (Image.bit (¬ ∃ j, i < j ∧ Same N (L.label (xs.get i)) (L.label (xs.get j))) = 1)

theorem last_iff (xs : List I) (i : Fin xs.length) :
    last L N xs i = true ↔
      ¬ ∃ j, i < j ∧ Same N (L.label (xs.get i)) (L.label (xs.get j)) := by
  simp [last]

theorem last_succ (x : I) (xs : List I) :
    last L N (x :: xs) ∘ Fin.succ = last L N xs := by
  funext i
  apply Bool.eq_iff_iff.mpr
  change last L N (x :: xs) i.succ = true ↔ _
  rw [last_iff, last_iff]
  simp [Fin.exists_fin_succ]

variable [DecidablePred (· ∈ N)]

theorem last_zero (x : I) (xs : List I) :
    last L N (x :: xs) 0 = true ↔ (L.choose N xs).any (L.test N x) ≠ true := by
  rw [last_iff, ne_eq, List.any_eq_true]
  erw [Fin.exists_fin_succ]
  simp only [List.get_cons_zero, lt_self_iff_false, false_and, false_or,
    Fin.succ_pos, true_and, Side.test_iff]
  apply not_congr
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨y,hy,h⟩ := L.choose_cover N xs _ (List.get_mem _ j)
    exact ⟨y,hy,hj.trans h.symm⟩
  rintro ⟨y,hy,h⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((L.choose_sub N xs).subset hy)
  exact ⟨j,h⟩

theorem final_rows (xs : List I) :
    ((List.finRange xs.length).filter (last L N xs)).map xs.get = L.choose N xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    erw [List.finRange_succ, List.filter_cons, List.filter_map,
      last_succ, Side.choose]
    split
    · rename_i h
      rw [ite_eq_right ((last_zero L N x xs).mp h), List.map_cons, List.map_map]
      exact congrArg (List.cons x) ih
    · rename_i h
      rw [ite_eq_left (not_not.mp (mt (last_zero L N x xs).mpr h)), List.map_map]
      exact ih

end GI.RAM.First.Quartic.Restriction
