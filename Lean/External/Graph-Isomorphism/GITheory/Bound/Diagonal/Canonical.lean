module

public import GITheory.Bound.Diagonal.Grouping
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Computing labels from an equality test

Use the least index with an equal row kernel. Unused labels have
empty fibers, and the induced top action fixes them.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] [Fintype I] [LinearOrder I]
    (S : System G Q I X) (R : I → I → Bool)

def Detects : Prop := ∀ i j, R i j = true ↔ S.rowKernel i = S.rowKernel j

def peers (i : I) := Finset.univ.filter (R i ·)

variable (h : S.Detects R)

def first (h : S.Detects R) (i : I) :=
  (peers R i).min' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h i i).mpr rfl⟩⟩

theorem first_kernel (i : I) : S.rowKernel i = S.rowKernel (S.first R h i) := by
  have he : S.first R h i ∈ peers R i := Finset.min'_mem _ _
  exact (h _ _).mp (Finset.mem_filter.mp he).2

theorem first_iff (i j : I) :
    S.first R h i = S.first R h j ↔ S.rowKernel i = S.rowKernel j := by
  constructor
  · intro he
    exact (S.first_kernel R h i).trans
      ((congrArg S.rowKernel he).trans (S.first_kernel R h j).symm)
  intro he
  have hf : peers R i = peers R j := by
    ext k
    simp only [peers,Finset.mem_filter,h _ _,he]
  unfold first
  congr 1

theorem first_first (i : I) : S.first R h (S.first R h i) = S.first R h i :=
  (S.first_iff R h _ _).mpr (S.first_kernel R h i).symm

variable (hs : Function.Surjective S.top)

include hs in
theorem first_move (i : I) (q : Q) :
    S.first R h (S.rows.act (S.first R h i) q) = S.first R h (S.rows.act i q) :=
  (S.first_iff R h _ _).mpr (S.rowKernel_move hs (S.first_kernel R h i).symm q)

def canonical (h : S.Detects R) (hs : Function.Surjective S.top) : Grouping S I where
  label := S.first R h
  action := {
    act := fun i q =>
      if S.first R h i = i then S.first R h (S.rows.act i q) else i
    act_one := by
      intro i
      rw [S.rows.act_one]
      split <;> first | assumption | rfl
    act_mul := by
      intro i q k
      by_cases hi : S.first R h i = i
      · simp only [ite_eq_left hi,ite_eq_left (S.first_first R h _),
          S.first_move R h hs,S.rows.act_mul]
      simp only [ite_eq_right hi]
  }
  coherent := by
    intro i q
    simp only [ite_eq_left (S.first_first R h i),S.first_move R h hs]
  uniform i j := (S.first_iff R h i j).mp

end GI.Faithful.Linked.System
