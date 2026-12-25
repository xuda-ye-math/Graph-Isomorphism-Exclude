module

public import GIE.Transport.Square
public import GIE.Transport.Coordinates

@[expose] public section

/-!
# A dictionary of actual monomials

Only the compact list is used by the algorithm. The uncompressed list
is a convenient finite index for the invariant. A retained column can
be evaluated again on any other row from its subset of input positions.
-/

noncomputable section

namespace GIE.Transport

open Finset Matrix

variable {I : Type*} [DecidableEq I]

def initial (l : List I) : List (Finset I) := ∅ :: l.map (fun i => {i})

def pairs (l : List (Finset I)) : List (Finset I) :=
  l.flatMap fun s => l.map fun t => s ∪ t

@[simp] theorem pairs_length (l : List (Finset I)) : (pairs l).length = l.length^2 := by
  simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate,pow_two]

theorem pairs_mem (l : List (Finset I)) (a : Finset I) :
    a ∈ pairs l ↔ ∃ s ∈ l, ∃ t ∈ l, s ∪ t = a := by
  simp [pairs]

theorem pairs_names (l : List (Finset I)) : Set.range (square l.get) = Set.range (pairs l).get := by
  ext a
  rw [Set.mem_range,Set.mem_range,← List.mem_iff_get,pairs_mem]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,l.get_mem i,_,l.get_mem j,rfl⟩
  · rintro ⟨s,hs,t,ht,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨(i,j),rfl⟩

def names (l : List I) : ℕ → List (Finset I)
  | 0 => initial l
  | i+1 => pairs (names l i)

theorem names_cover (l : List I) (h : ∀ i, i ∈ l) (i : ℕ) :
    Covers (names l i).get (2^i) := by
  induction i with
  | zero =>
    intro s hs
    obtain ⟨_|j,rfl⟩ := first_covers s (by simpa using hs)
    · exact List.mem_iff_get.mp List.mem_cons_self
    · exact List.mem_iff_get.mp (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨j,h j,rfl⟩))
  | succ i ih =>
    rw [pow_succ', names]
    intro s hs
    change s ∈ Set.range (pairs (names l i)).get
    rw [← pairs_names]
    exact ih.square s hs

variable (K : Type*) [Field K] (A : Family I)

def values (s : Finset I) (x : A) : K := indicator K s x.val

def evaluate (l : List (Finset I)) := rows K A l.get

theorem table_pairs (l : List (Finset I)) :
    SameColumns (doubled (evaluate K A l)) (evaluate K A (pairs l)) := by
  rw [evaluate,doubled_rows]
  apply same_of_span
  · intro j
    obtain ⟨u,hu⟩ := (show square l.get j ∈ Set.range (pairs l).get by
      rw [← pairs_names]; exact ⟨j,rfl⟩)
    exact Submodule.subset_span ⟨u,by ext; simp only [evaluate,rows,Matrix.col_apply, Matrix.of_apply,hu]⟩
  · intro j
    obtain ⟨u,hu⟩ := (show (pairs l).get j ∈ Set.range (square l.get) by
      rw [pairs_names]; exact ⟨j,rfl⟩)
    exact Submodule.subset_span ⟨u,by ext; simp only [evaluate,rows,Matrix.col_apply, Matrix.of_apply,hu]⟩

def trim (l : List (Finset I)) := pivots K (values K A) l

def compact (l : List I) : ℕ → List (Finset I)
  | 0 => trim K A (initial l)
  | i+1 => trim K A (pairs (compact l i))

theorem trim_size (l : List (Finset I)) : (trim K A l).length ≤ A.card := by
  simpa [trim] using pivot_count K (values K A) l

theorem trim_independent (l : List (Finset I)) :
    LinearIndependent K (evaluate K A (trim K A l)).col :=
  pivot_indexed K (values K A) l

theorem trim_spans (l : List (Finset I)) :
    SameColumns (evaluate K A l) (evaluate K A (trim K A l)) :=
  table_pivots K (values K A) l

theorem compact_size (l : List I) (i : ℕ) : (compact K A l i).length ≤ A.card := by
  cases i <;> rw [compact] <;> exact trim_size K A _

theorem compact_independent (l : List I) (i : ℕ) :
    LinearIndependent K (evaluate K A (compact K A l i)).col := by
  cases i <;> rw [compact] <;> exact trim_independent K A _

theorem compact_spans (l : List I) (i : ℕ) :
    SameColumns (evaluate K A (names l i)) (evaluate K A (compact K A l i)) := by
  induction i with
  | zero => exact trim_spans K A _
  | succ i ih =>
    rw [names,compact]
    exact ((((table_pairs K A _).symm.trans ih.double).trans (table_pairs K A _))).trans
      (trim_spans K A _)

theorem compact_test (l : List I) (i : ℕ) :
    let C := evaluate K A (compact K A l i)
    GramSafe (evaluate K A (names l i)) ↔ IsUnit (Cᵀ * C) :=
  (compact_spans K A l i).safe.trans (safe_of_basis (compact_independent K A l i))

end GIE.Transport
