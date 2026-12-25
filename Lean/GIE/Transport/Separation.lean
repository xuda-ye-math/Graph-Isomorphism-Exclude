module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Separation of two supports by low-degree Boolean monomials

After canceling the common rows, a nonzero difference invisible up to
degree d must occupy at least 2^(d+1) rows. The proof splits on a varying
coordinate and works in all characteristics, including two.
-/

namespace GIE.Transport

open Finset

abbrev Family (I : Type*) := Finset (Finset I)

variable {I K : Type*} [DecidableEq I] [Field K]

def indicator (K : Type*) [Field K] (s A : Finset I) : K := if s ⊆ A then 1 else 0

def entry (K : Type*) [Field K] (A : Family I) (s : Finset I) : K :=
  ∑ a ∈ A, indicator K s a

def Agree (K : Type*) [Field K] (A B : Family I) (d : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ d → entry K A s = entry K B s

variable {A B : Family I} {d : ℕ}

@[simp] theorem entry_empty (A : Family I) : entry K A ∅ = (A.card : K) := by
  simp [entry, indicator]

theorem Agree.cancel (h : Agree K A B d) : Agree K (A \ B) (B \ A) d := by
  intro s hs
  have e := h s hs
  have x := sum_sdiff (f := indicator K s) (inter_subset_left (s₁ := A) (s₂ := B))
  have y := sum_sdiff (f := indicator K s) (inter_subset_right (s₁ := A) (s₂ := B))
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at x
  rw [show B \ (A ∩ B) = B \ A by ext; simp] at y
  exact add_right_cancel (x.trans (e.trans y.symm))

def pos (A : Family I) (i : I) := A.filter (fun a => i ∈ a)
def neg (A : Family I) (i : I) := A.filter (fun a => i ∉ a)

theorem split_card (A : Family I) (i : I) : (pos A i).card + (neg A i).card = A.card :=
  card_filter_add_card_filter_not _

theorem at_pos (A : Family I) (s : Finset I) (i : I) :
    entry K (pos A i) s = entry K A (insert i s) := by
  rw [entry, pos, sum_filter, entry]
  apply sum_congr rfl
  intro a _
  by_cases h : i ∈ a <;> simp [indicator, insert_subset_iff, h]

theorem partition (A : Family I) (s : Finset I) (i : I) :
    entry K (pos A i) s + entry K (neg A i) s = entry K A s :=
  sum_filter_add_sum_filter_not _ _ _

theorem Agree.split (h : Agree K A B (d+1)) (i : I) :
    Agree K (pos A i) (pos B i) d ∧ Agree K (neg A i) (neg B i) d := by
  have e : Agree K (pos A i) (pos B i) d := by
    intro s hs
    rw [at_pos, at_pos]
    exact h _ ((card_insert_le ..).trans (Nat.add_le_add_right hs 1))
  refine ⟨e, fun s hs => ?_⟩
  apply add_left_cancel (a := entry K (pos A i) s)
  rw [partition, e s hs, partition]
  exact h _ (Nat.le_succ_of_le hs)

end GIE.Transport
