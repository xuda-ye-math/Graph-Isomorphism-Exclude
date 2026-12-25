module

public import GIE.Transport.Names

@[expose] public section

/-!
# Levels of the formal tower and the small-prime test

A name at level j has at most 2^j positions. Every subset of this size
occurs, irrespective of the order used to list the original positions.
-/

namespace GIE.Transport

open Finset Matrix

variable {I J L : Type*} [DecidableEq I]

def Level (f : J → Finset I) (s : ℕ) : Prop :=
  Covers f s ∧ ∀ j, (f j).card ≤ s

theorem Level.square {f : J → Finset I} {s : ℕ} (h : Level f s) :
    Level (square f) (2*s) := by
  refine ⟨h.1.square,?_⟩
  rintro ⟨i,j⟩
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h.2 i) (h.2 j))

theorem level_names (l : List I) (h : ∀ i, i ∈ l) (i : ℕ) :
    Level (names l i).get (2^i) := by
  refine ⟨names_cover l h i,?_⟩
  induction i with
  | zero =>
    intro j
    have hj : (names l 0).get j ∈ ∅ :: l.map (fun i => {i} : I → Finset I) := List.get_mem _ j
    rw [List.mem_cons,List.mem_map] at hj
    rcases hj with he|⟨x,_,he⟩
    · rw [he]; simp
    · rw [← he]; simp
  | succ i ih =>
    rw [names, pow_succ']
    intro j
    obtain ⟨q,hq⟩ := (show (pairs (names l i)).get j ∈ Set.range (square (names l i).get) by
      rw [pairs_names]; exact ⟨j,rfl⟩)
    rw [← hq]
    exact (Level.square ⟨names_cover l h i,ih⟩).2 q

theorem pairs_subset {l r : List (Finset I)} (h : l ⊆ r) : pairs l ⊆ pairs r := by
  intro x hx
  obtain ⟨s,hs,t,ht,rfl⟩ := (pairs_mem _ _).mp hx
  exact (pairs_mem _ _).mpr ⟨s,h hs,t,h ht,rfl⟩

theorem compact_subset (K : Type*) [Field K] (A : Family I) (l : List I) (i : ℕ) :
    compact K A l i ⊆ names l i := by
  induction i with
  | zero => exact (pivot_names K (values K A) (initial l)).subset
  | succ i ih =>
    rw [compact,names]
    exact List.Subset.trans (pivot_names K _ _).subset (pairs_subset ih)

variable (K : Type*) [Field K]

theorem Level.columns [Fintype J] [Fintype L] {f : J → Finset I} {g : L → Finset I}
    {s : ℕ} (hf : Level f s) (hg : Level g s) (A : Family I) :
    SameColumns (rows K A f) (rows K A g) := by
  apply same_of_span
  · intro j
    obtain ⟨i,hi⟩ := hg.1 (f j) (hf.2 j)
    exact Submodule.subset_span ⟨i, by ext; simp only [rows,col_apply,of_apply,hi]⟩
  · intro i
    obtain ⟨j,hj⟩ := hf.1 (g i) (hg.2 i)
    exact Submodule.subset_span ⟨j, by ext; simp only [rows,col_apply,of_apply,hj]⟩

theorem Level.test {f : J → Finset I} {s : ℕ} (hf : Level f s) (A B : Family I) :
    moment K A f = moment K B f ↔ Agree K A B s := by
  constructor
  · intro eq t ht
    obtain ⟨j,rfl⟩ := hf.1 t ht
    exact congrFun eq j
  · exact fun h => funext (fun j => h _ (hf.2 j))

def passes (A : Family I) (l : List I) (i : ℕ) : Prop :=
  let C := evaluate K A (compact K A l i)
  IsUnit (Cᵀ * C)

theorem safe_levels (v : ℕ) (A B : Family I) (l : List I) (d : ℕ) :
    ∃ p ≤ primeCap v (max A.card B.card) (2*(d+1)), ∃ _ : Fact p.Prime,
      v < p ∧ ∀ i ≤ d, passes (ZMod p) A l i ∧ passes (ZMod p) B l i := by
  obtain ⟨p,hp,pr,gt,safe⟩ := common_prime v A B (ι := Fin (d+1))
    (J := fun i => Fin (names l i.val).length) (fun i => (names l i.val).get)
  rw [Fintype.card_fin] at hp
  refine ⟨p,hp,pr,gt,fun i hi => ?_⟩
  have e := safe ⟨i,Nat.lt_succ_of_le hi⟩
  exact ⟨(compact_test _ A l i).mp e.1,(compact_test _ B l i).mp e.2⟩

end GIE.Transport
