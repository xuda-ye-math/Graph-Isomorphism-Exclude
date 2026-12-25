module

public import GITheory.LogSquared.Classical.Pivot

@[expose] public section

/-!
# Selecting at most one dual generator per dimension
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable [DecidableEq E]

def selectForms (s : List V) : List (Dual E V) → List (Dual E V)
  | [] => []
  | f :: fs =>
    match pivot f s with
    | none => selectForms s fs
    | some x => f :: selectForms (s.map (removeAt f x)) fs

theorem select_mem (s : List V) (fs : List (Dual E V)) :
    ∀ f ∈ selectForms s fs, f ∈ fs ∧ f ≠ 0 := by
  induction fs generalizing s with
  | nil => simp [selectForms]
  | cons f fs ih =>
    rw [selectForms]
    split
    · intro g hg
      obtain ⟨h,hg⟩ := ih _ _ hg
      exact ⟨List.mem_cons_of_mem _ h,hg⟩
    next x h =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨List.mem_cons_self, fun hz => (pivot_hit h).2 (by rw [hz]; rfl)⟩
      obtain ⟨h,hg⟩ := ih _ _ hg
      exact ⟨List.mem_cons_of_mem _ h,hg⟩

theorem select_zero (s : List V) (fs : List (Dual E V)) (x : V) (hx : x ∈ hull E s)
    (h : ∀ f ∈ selectForms s fs, f x = 0) : ∀ f ∈ fs, f x = 0 := by
  induction fs generalizing s with
  | nil => simp
  | cons f fs ih =>
    rw [selectForms] at h
    simp only [List.forall_mem_cons]
    split at h
    next he => exact ⟨LinearMap.mem_ker.mp (pivot_none he hx),ih s hx h⟩
    next y he =>
      simp only [List.forall_mem_cons] at h
      obtain ⟨hy,hn⟩ := pivot_hit he
      exact ⟨h.1,ih _ (by rw [removeAt_hull hy hn]; exact ⟨hx,h.1⟩) h.2⟩

variable [FiniteDimensional E V]

theorem select_length (s : List V) (fs : List (Dual E V)) :
    (selectForms s fs).length ≤ finrank E (hull E s) := by
  induction fs generalizing s with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    rw [selectForms]
    split
    · exact ih s
    next x he =>
      obtain ⟨hx,hn⟩ := pivot_hit he
      have hlt : hull E (s.map (removeAt f x)) < hull E s := by
        rw [removeAt_hull hx hn]
        refine lt_iff_le_not_ge.mpr ⟨inf_le_left,?_⟩
        exact fun ht =>
          hn (LinearMap.mem_ker.mp (ht (show x ∈ hull E s from subset_span hx)).2)
      exact Nat.succ_le_of_lt ((ih _).trans_lt (finrank_lt_finrank_of_lt hlt))

theorem select_spans {s : List V} {fs : List (Dual E V)} (hs : Spans E s)
    (hf : Spans E fs) : Spans E (selectForms s fs) := by
  apply span_eq_top_of_ne_zero
  intro x hx
  obtain ⟨g,hg,hn⟩ := separates hf hx
  by_contra! h
  exact hn (select_zero s fs x (by rw [hull,hs]; exact mem_top) h g hg)

end GI.LogSquared.Classical.Twist.Data
