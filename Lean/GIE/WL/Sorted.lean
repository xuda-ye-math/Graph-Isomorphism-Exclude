module

public import GIE.Closure.Count
public import Mathlib.Data.Multiset.Sort

@[expose] public section

/-! # Lexicographic order of equal-length sorted multisets -/

noncomputable section
namespace GIE.WL

open GIE.Closure

variable {β V : Type} [LinearOrder β] {l r : List β}

/-- At the first differing value, the earlier sorted list has more copies. -/
def Wins (l r : List β) :=
  ∃ a, r.count a < l.count a ∧ ∀ b, b < a → l.count b = r.count b

private theorem absent {a b : β} (s : List.Pairwise (· ≤ ·) (a :: l)) (h : b < a) :
    (a :: l).count b = 0 := by
  apply List.count_eq_zero.mpr
  intro w
  rcases List.mem_cons.mp w with e | m
  · exact h.ne e
  · exact h.not_ge ((List.pairwise_cons.mp s).1 b m)

private theorem wins_of_lt (s : List.Pairwise (· ≤ ·) l) (u : List.Pairwise (· ≤ ·) r)
    (e : l.length = r.length) (h : l < r) : Wins l r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact (lt_irrefl _ h).elim
    | cons => simp at e
  | cons a l ih =>
    cases r with
    | nil => simp at e
    | cons b r =>
      rcases List.cons_lt_cons_iff.mp h with ab | ⟨rfl,lt⟩
      · refine ⟨a,?_,fun c ca => (absent s ca).trans (absent u (ca.trans ab)).symm⟩
        rw [absent u ab]
        simp
      · obtain ⟨c,hi,lo⟩ := ih (List.pairwise_cons.mp s).2
          (List.pairwise_cons.mp u).2 (by simpa using e) lt
        refine ⟨c,?_,fun d dc => ?_⟩
        · simpa only [List.count_cons,Nat.add_lt_add_iff_right] using hi
        · rw [List.count_cons,List.count_cons,lo d dc]

theorem wins_iff (s : List.Pairwise (· ≤ ·) l) (u : List.Pairwise (· ≤ ·) r)
    (e : l.length = r.length) : l < r ↔ Wins l r := by
  refine ⟨wins_of_lt s u e,?_⟩
  rintro ⟨a,h,p⟩
  rcases lt_trichotomy l r with lt | eq | gt
  · exact lt
  · exact (h.ne (congrArg (List.count a) eq.symm)).elim
  · obtain ⟨b,k,q⟩ := wins_of_lt u s e.symm gt
    rcases lt_trichotomy a b with ab | rfl | ba
    · exact (h.ne (q _ ab)).elim
    · exact (h.not_ge k.le).elim
    · exact (k.ne (p _ ba)).elim

variable [Fintype V]

def rows (f : V → β) := (Finset.univ.val.map f).sort (· ≤ ·)

theorem rows_length (f : V → β) : (rows f).length = Fintype.card V := by
  simp [rows]

theorem rows_iff (f g : V → β) : rows f < rows g ↔ Wins (rows f) (rows g) :=
  wins_iff (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _)
    ((rows_length f).trans (rows_length g).symm)

theorem count_rows (f : V → β) (b : β) :
    (rows f).count b = amount (fun z => f z = b) := by
  unfold rows
  rw [← Multiset.coe_count,Multiset.sort_eq,Multiset.count_map,amount,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [eq_comm (a := b)]
  rfl

theorem occurs (f : V → β) (b : β) (h : 0 < (rows f).count b) : ∃ v, f v = b := by
  have u : b ∈ (↑(rows f) : Multiset β) := Multiset.mem_coe.mpr (List.count_pos_iff.mp h)
  unfold rows at u
  rw [Multiset.sort_eq,Multiset.mem_map] at u
  obtain ⟨x,_,e⟩ := u
  exact ⟨x,e⟩

end GIE.WL
