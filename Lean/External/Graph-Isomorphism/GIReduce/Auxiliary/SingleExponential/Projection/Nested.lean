module

public import GIReduce.Auxiliary.SingleExponential.Projection.Side

@[expose] public section

/-!
# The first third outside one active factor

Accumulate the other factors in their displayed order. The first
prefix reaching one third has size at most five twelfths. Adding
the omitted factor gives at most half the total degree. Thus either
cut and both complements have the required size.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Parts

open GI.FiniteAlgebra GI.Position.Batches
open Equiv

variable {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s k : ℕ}

def width (p : Parts K s I) (d : Finset I) := ∑ i ∈ d, p.n i

theorem complement (p : Parts K s I) (d : Finset I) :
    p.width d + p.width dᶜ = s := (Finset.sum_add_sum_compl d p.n).trans p.sum

def Balanced (p : Parts K s I) (d : Finset I) :=
  s ≤ 3 * p.width d ∧ 3 * p.width d ≤ 2*s

theorem balanced_compl (p : Parts K s I) {d : Finset I} (h : p.Balanced d) :
    p.Balanced dᶜ := by
  have := p.complement d
  unfold Balanced at *
  omega

omit [DecidableEq I] in
theorem Balanced.smaller {p : Parts K s I} {d : Finset I} (h : p.Balanced d) :
    4 * p.width d ≤ 3*s := by unfold Balanced at h; omega

omit [DecidableEq I] in
theorem Balanced.positive {p : Parts K s I} {d : Finset I} (h : p.Balanced d) (hs : 0 < s) :
    0 < p.width d := by unfold Balanced at h; omega

def before (i : Fin k) (r : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => j ≠ i ∧ j.val < r

theorem before_iff (i j : Fin k) (r : ℕ) :
    j ∈ before i r ↔ j ≠ i ∧ j.val < r := by simp [before]

theorem before_end (i : Fin k) : before i k = Finset.univ.erase i := by
  ext j
  simp [before]

theorem omitted (i : Fin k) (r : ℕ) : i ∉ before i r := by simp [before]

variable (p : Parts K s (Fin k)) (i : Fin k)
    (small : ∀ j, 12 * p.n j ≤ s)

theorem step (r : ℕ) (h : r < k) :
    p.width (before i (r+1)) ≤ p.width (before i r) + p.n ⟨r,h⟩ := by
  let j : Fin k := ⟨r,h⟩
  have incl : before i (r+1) ⊆ insert j (before i r) := by
    intro t ht
    obtain ⟨ne,lt⟩ := (before_iff _ _ _).mp ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with hl|he
    · exact Finset.mem_insert_of_mem ((before_iff _ _ _).mpr ⟨ne,hl⟩)
    exact Finset.mem_insert.mpr (Or.inl (Fin.ext he))
  have hj : j ∉ before i r := by simp [j,before]
  unfold width
  have hsum := Finset.sum_le_sum_of_subset incl (f := p.n)
  rw [Finset.sum_insert hj,Nat.add_comm (p.n j)] at hsum
  exact hsum

include small

theorem reaches : s ≤ 3 * p.width (before i k) := by
  have e : p.width (before i k) + p.n i = s := by
    rw [width,before_end,Finset.sum_erase_add _ _ (Finset.mem_univ _),p.sum]
  have := small i
  omega

def stop := Nat.find (show ∃ r, s ≤ 3 * p.width (before i r) from ⟨k,p.reaches i small⟩)

theorem stop_spec : s ≤ 3 * p.width (before i (p.stop i small)) :=
  Nat.find_spec (show ∃ r, s ≤ 3 * p.width (before i r) from ⟨k,p.reaches i small⟩)

theorem stop_le : p.stop i small ≤ k := Nat.find_min' _ (p.reaches i small)

def inner := before i (p.stop i small)
def outer := insert i (p.inner i small)

theorem start : 0 < p.stop i small := by
  have hs := p.stop_spec i small
  have hpos := p.positive i
  have hsmall := small i
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at hs
  simp [before,width] at hs
  omega

theorem inner_size :
    s ≤ 3 * p.width (p.inner i small) ∧ 12 * p.width (p.inner i small) ≤ 5*s := by
  refine ⟨p.stop_spec i small,?_⟩
  let r := p.stop i small - 1
  have e : r + 1 = p.stop i small := Nat.sub_add_cancel (p.start i small)
  have lt : r < p.stop i small := (Nat.lt_succ_self r).trans_le e.le
  have h := Nat.lt_of_not_ge (Nat.find_min (show ∃ r, s ≤ 3 * p.width (before i r) from ⟨k,p.reaches i small⟩) lt)
  have hk := lt.trans_le (p.stop_le i small)
  have add := p.step i r hk
  have a := small ⟨r,hk⟩
  rw [e] at add
  unfold inner
  omega

theorem outer_size :
    s ≤ 3 * p.width (p.outer i small) ∧ 2 * p.width (p.outer i small) ≤ s := by
  have h : p.width (p.outer i small) = p.n i + p.width (p.inner i small) :=
    Finset.sum_insert (omitted _ _)
  obtain ⟨a,b⟩ := p.inner_size i small
  have := small i
  omega

theorem inner_balanced : p.Balanced (p.inner i small) := by
  obtain ⟨a,b⟩ := p.inner_size i small
  unfold Balanced
  omega

theorem outer_balanced : p.Balanced (p.outer i small) := by
  obtain ⟨a,b⟩ := p.outer_size i small
  unfold Balanced
  omega

end GI.Auxiliary.SingleExponential.Recursion.Parts
