module

public import GIE.Transport.Detect
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Formal tensor coordinates and the Gram matrix

A coordinate is named by the set of nonconstant factors in its
monomial. Distinct coordinates may have the same name. These large
matrices appear only in invariants, never as machine inputs.
-/

namespace GIE.Transport

open Finset Matrix

variable {I : Type*} [DecidableEq I] {J : Type*}

def first : Option I → Finset I
  | none => ∅
  | some i => {i}

def square (f : J → Finset I) (q : J × J) := f q.1 ∪ f q.2

def Covers (f : J → Finset I) (d : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ d → ∃ j, f j = s

theorem first_covers : Covers (first (I := I)) 1 := by
  intro s hs
  by_cases h : s = ∅
  · exact ⟨none,h.symm⟩
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  obtain ⟨i,rfl⟩ := card_eq_one.mp (by omega : s.card = 1)
  exact ⟨some i,rfl⟩

theorem Covers.square {f : J → Finset I} {d : ℕ} (h : Covers f d) :
    Covers (square f) (2*d) := by
  intro s hs
  obtain ⟨t,ht,e⟩ := le_card_iff_exists_subset_card.mp (min_le_right d s.card)
  obtain ⟨x,hx⟩ := h t (by omega)
  obtain ⟨y,hy⟩ := h (s \ t) (by rw [card_sdiff_of_subset ht]; omega)
  exact ⟨(x,y),by simpa only [Transport.square, hx, hy] using union_sdiff_of_subset ht⟩

variable (K : Type*) [Field K]

def rows (A : Family I) (f : J → Finset I) : Matrix A J K :=
  Matrix.of fun a j => indicator K (f j) a.val

def moment (A : Family I) (f : J → Finset I) (j : J) := entry K A (f j)

theorem indicator_union (x y a : Finset I) :
    indicator K (x ∪ y) a = indicator K x a * indicator K y a := by
  by_cases hx : x ⊆ a <;> by_cases hy : y ⊆ a <;>
    simp [indicator, union_subset_iff, hx, hy]

theorem rows_square (A : Family I) (f : J → Finset I) (a : A) (i j : J) :
    rows K A (square f) a (i,j) = rows K A f a i * rows K A f a j :=
  indicator_union _ _ _ _

theorem gram (A : Family I) (f : J → Finset I) (i j : J) :
    ((rows K A f)ᵀ * rows K A f) i j = moment K A (square f) (i,j) := by
  rw [Matrix.mul_apply]
  change (∑ a : A, indicator K (f i) a.val * indicator K (f j) a.val) =
    ∑ a ∈ A, indicator K (f i ∪ f j) a
  simp_rw [← indicator_union]
  exact sum_attach A (indicator K (f i ∪ f j))

theorem gram_iff (A B : Family I) (f : J → Finset I) :
    (rows K A f)ᵀ * rows K A f = (rows K B f)ᵀ * rows K B f ↔
      moment K A (square f) = moment K B (square f) := by
  constructor
  · intro h
    funext ⟨i,j⟩
    rw [← gram, h, gram]
  · intro h
    ext i j
    rw [gram, h, gram]

theorem detect_moment [Fintype I] (A B : Family I) (f : J → Finset I)
    {d : ℕ} (hf : Covers f d)
    (hd : min (Fintype.card I) (Nat.log 2 (A.card+B.card)) ≤ d) :
    moment K A f = moment K B f ↔ A = B := by
  refine ⟨fun h => detect (K := K) ?_ hd, fun h => h ▸ rfl⟩
  intro s hs
  obtain ⟨j,rfl⟩ := hf s hs
  exact congrFun h j

end GIE.Transport
