module

public import GIE.Transport.Spans
public import GIReduce.Algebra.Finite.RowBasis

@[expose] public section

/-!
# Selecting actual columns from a list of names

A name is retained precisely when its value is independent of the
strict suffix. Every test therefore uses data from the original list.
-/

noncomputable section

namespace GIE.Transport

open GI.FiniteAlgebra Matrix

variable {I V : Type*} (K : Type*) [Field K] [AddCommGroup V] [Module K V]

def pivots (v : I → V) : List I → List I
  | [] => []
  | i :: l => by
    classical
    exact if v i ∈ rowSpan K (l.map v) then pivots v l else i :: pivots v l

theorem pivot_span (v : I → V) (l : List I) :
    rowSpan K ((pivots K v l).map v) = rowSpan K (l.map v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pivots, List.map_cons]
    split
    · rename_i h
      rw [ih]
      apply le_antisymm
      · exact Submodule.span_mono fun x hx => List.mem_cons_of_mem _ hx
      · apply Submodule.span_le.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · exact h
        · exact row_mem h'
    · rw [List.map_cons]
      ext x
      rw [rowSpan_cons,rowSpan_cons,ih]

theorem pivot_independent (v : I → V) (l : List I) :
    LinearIndependent K ((pivots K v l).map v).get := by
  induction l with
  | nil => rw [pivots, List.map_nil]; have : IsEmpty (Fin ([] : List V).length) := inferInstanceAs (IsEmpty (Fin 0)); exact linearIndependent_empty_type
  | cons i l ih =>
    by_cases h : v i ∈ rowSpan K (l.map v)
    · rw [pivots,ite_eq_left h]
      exact ih
    · rw [pivots,ite_eq_right h,List.map_cons]
      exact independent_cons ih (by rwa [pivot_span])

theorem pivot_count [Module.Finite K V] (v : I → V) (l : List I) :
    (pivots K v l).length ≤ Module.finrank K V := by
  simpa using (pivot_independent K v l).fintype_card_le_finrank

theorem pivot_names (v : I → V) (l : List I) :
    (pivots K v l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons i l ih =>
    rw [pivots]
    split
    · exact .cons i ih
    · exact .cons_cons i ih

theorem pivot_indexed (v : I → V) (l : List I) :
    LinearIndependent K (fun i => v ((pivots K v l).get i)) := by
  let s := pivots K v l
  let e : Fin s.length ≃o Fin (s.map v).length := Fin.castOrderIso (by simp)
  have eq : (s.map v).get ∘ e = fun i => v (s.get i) := by
    funext i
    simp [e]
  exact eq ▸ (pivot_independent K v l).comp e e.injective

theorem values_span (v : I → V) (l : List I) :
    rowSpan K (l.map v) = Submodule.span K (Set.range (fun i => v (l.get i))) := by
  unfold rowSpan
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,List.mem_map,Set.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact ⟨j,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem l i,rfl⟩

variable {m : Type*}

def table (v : I → m → K) (l : List I) : Matrix m (Fin l.length) K :=
  Matrix.of fun i j => v (l.get j) i

theorem table_pivots (v : I → m → K) (l : List I) :
    SameColumns (table K v l) (table K v (pivots K v l)) := by
  have eq : Submodule.span K (Set.range (table K v (pivots K v l)).col) =
      Submodule.span K (Set.range (table K v l).col) :=
    (values_span K v _).symm.trans ((pivot_span K v l).trans (values_span K v l))
  apply same_of_span
  · intro j
    rw [eq]
    exact Submodule.subset_span ⟨j,rfl⟩
  · intro j
    rw [← eq]
    exact Submodule.subset_span ⟨j,rfl⟩

end GIE.Transport
