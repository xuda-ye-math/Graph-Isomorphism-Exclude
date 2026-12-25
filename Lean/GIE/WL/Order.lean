module

public import GIE.WL.Histogram

@[expose] public section

/-! # The lexicographic order computed by one program round -/

noncomputable section
namespace GIE.WL

open GIE.Triples GIE.Boundary GIE.Pieces
open GIE.Saturation (rank_lt)
open scoped Classical

variable {n : ℕ} {c : Dye n}

theorem step_order (A : Cut n) (h : ∀ w, c w < width n) (x y : Site n) :
    step A c x < step A c y ↔ c x < c y ∨ c x = c y ∧ table A c x < table A c y := by
  rw [step,refineAt,rank_lt]
  change (∃ i : Fin (span n), (∀ j : Fin (span n), j < i →
    key A 1 c x j.val = key A 1 c y j.val) ∧ key A 1 c x i.val < key A 1 c y i.val) ↔ _
  have pos : 0 < span n := by unfold span; omega
  constructor
  · rintro ⟨⟨i,hi⟩,e,l⟩
    cases i with
    | zero => exact .inl l
    | succ i =>
      refine .inr ⟨e ⟨0,pos⟩ (Nat.succ_pos i), (rows_iff _ _).mpr ⟨i,?_,?_⟩⟩
      · change key A 1 c x (i+1) < key A 1 c y (i+1) at l
        rw [key_count A h,key_count A h] at l
        change (table A c y).count i < (table A c x).count i
        omega
      · intro j u
        have eq : key A 1 c x (j+1) = key A 1 c y (j+1) :=
          e ⟨j+1,(Nat.succ_lt_succ u).trans hi⟩ (Nat.succ_lt_succ u)
        rw [key_count A h,key_count A h] at eq
        change (table A c x).count j = (table A c y).count j
        have := at_most A c x j
        have := at_most A c y j
        omega
  · rintro (hxy | ⟨eq,l⟩)
    · exact ⟨⟨0,pos⟩,fun _ j => (Nat.not_lt_zero _ j).elim,hxy⟩
    obtain ⟨i,lt,e⟩ := (rows_iff _ _).mp l
    change (table A c y).count i < (table A c x).count i at lt
    refine ⟨⟨i+1,in_range h ((Nat.zero_le _).trans_lt lt)⟩,?_,?_⟩
    · rintro ⟨j,hj⟩ u
      cases j with
      | zero => exact eq
      | succ j =>
        change key A 1 c x (j+1) = key A 1 c y (j+1)
        rw [key_count A h,key_count A h]
        exact congrArg (n - ·) (e _ (Nat.lt_of_succ_lt_succ u))
    · change key A 1 c x (i+1) < key A 1 c y (i+1)
      rw [key_count A h,key_count A h]
      have := at_most A c x i
      omega

end GIE.WL
