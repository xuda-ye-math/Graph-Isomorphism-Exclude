module

public import GIReduce.Abelian.Types.SparseRow

@[expose] public section

/-!
# Filling the skipped column or certifying failure

A rejected row outside the anchor cannot belong to any full match,
including a match in the projected table. Otherwise every missing
entry is reconstructed exactly, preserving the generator bound.
-/

namespace GI.Abelian.Types.Sparse

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {G I : Type*} [Group G]

variable [DecidableEq I] (l : List I) (a b : I) (u : G)
    (r : I → Cell G) (M : Grid G I)

def ready : Bool := (l.erase a).all fun i => (pick (M i) (l.erase b)).isSome

def fill : Grid G I := fun i j =>
  if i = a then r j
  else if j = b then
    (pick (M i) (l.erase b)).bind fun e => rebuild u (r e.1) (some e.2)
  else M i j

def finish : Option (Grid G I) := if ready l a b M then some (fill l a b u r M) else none

variable (hn : l.Nodup) (hf : ∀ i, i ∈ l)

omit [Group G] in
include hf in
theorem row_found (h : ready l a b M = true) (i : I) (hi : i ≠ a) :
    ∃ j v, pick (M i) (l.erase b) = some (j,v) := by
  obtain ⟨⟨j,v⟩,he⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp h i ((List.mem_erase_of_ne hi).mpr (hf i)))
  exact ⟨j,v,he⟩

include hn in
theorem fill_bound (n : ℕ) (h₁ : ∀ j w, r j = some w → w.generators.length ≤ n)
    (h₂ : ∀ i j, i ≠ a → j ≠ b → ∀ w, M i j = some w → w.generators.length ≤ n)
    (i j : I) (w : GeneratorCoset G) (hw : fill l a b u r M i j = some w) :
    w.generators.length ≤ n := by
  unfold fill at hw
  split at hw
  · exact h₁ _ _ hw
  next hi =>
    split at hw
    · obtain ⟨⟨k,v⟩,he,hv⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨hk,hv'⟩ := picked he
      exact rebuild_bound (fun c hc => h₂ i k hi (hn.mem_erase_iff.mp hk).1 c
        (hv'.trans hc)) hv
    next hj => exact h₂ i j hi hj w hw

variable {T : Table G I} (h : Rectangle T) (hu : u ∈ T a b)
    (h₁ : ∀ j, answers (r j) = T a j)
    (h₂ : ∀ i j, i ≠ a → j ≠ b → answers (M i j) = T i j)

include h hu h₁ h₂ hn hf in
theorem fill_eq (hr : ready l a b M = true) (i j : I) :
    answers (fill l a b u r M i j) = T i j := by
  unfold fill
  split
  next hi => rw [hi,h₁]
  next hi =>
    split
    next hj =>
      subst j
      obtain ⟨k,v,he⟩ := row_found l a b M hf hr i hi
      obtain ⟨hk,hv⟩ := picked he
      rw [he,Option.bind_some]
      exact rebuild_eq h hu (h₁ k) (by
        have he' := h₂ i k hi (hn.mem_erase_iff.mp hk).1
        rw [hv] at he'
        exact he')
    next hj => exact h₂ i j hi hj

include h hu h₂ hn hf in
theorem failure (hr : ready l a b M ≠ true)
    {Q : Type*} [Group Q] (π : G →* Q) (act : RightAction Q I) :
    Matches act (fun i j => π '' T i j) = ∅ := by
  rw [Ne,ready,List.all_eq_true] at hr
  obtain ⟨i,hi,hnone⟩ := not_forall₂.mp hr
  have hnone' : pick (M i) (l.erase b) = none := by
    cases he : pick (M i) (l.erase b) with
    | none => rfl
    | some v => exact (hnone (Option.isSome_iff_exists.mpr ⟨_,he⟩)).elim
  have hai := (hn.mem_erase_iff.mp hi).1
  apply excludes h hu hai _ π act
  intro j hj
  rw [← h₂ i j hai hj,absent hnone' j ((List.mem_erase_of_ne hj).mpr (hf j))]
  rfl

end GI.Abelian.Types.Sparse
