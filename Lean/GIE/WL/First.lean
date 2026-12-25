module

public import GIE.WL.Standard

@[expose] public section

/-! # First stable partition and the cubic bound on strict changes -/

noncomputable section
namespace GIE.WL

open GIE.Closure Set
open scoped Classical

variable {V : Type} [Fintype V] (F : SimpleGraph V)

theorem halts : ∃ i ≤ Nat.card (Triple V), Stops F i := by
  by_contra! h
  have l (i) (e : i ≤ Nat.card (Triple V) + 1) : i ≤ Nat.card (range (sequence F i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have u : i ≤ Nat.card (Triple V) := Nat.le_of_succ_le_succ e
      exact (ih (by omega)).trans_lt (growth (refines F i) (h i u))
  have v : Nat.card (range (sequence F (Nat.card (Triple V) + 1))) ≤ Nat.card (Triple V) :=
    Nat.card_le_card_of_surjective _ rangeFactorization_surjective
  exact (Nat.not_succ_le_self _ ((l _ le_rfl).trans v))

theorem exists_stop : ∃ i, Stops F i := by
  obtain ⟨i,_,v⟩ := halts F
  exact ⟨i,v⟩

def first := Nat.find (exists_stop F)

def finalName := sequence F (first F)

def pair (x y : V) := finalName F (x,y,y)

theorem first_stable : Stops F (first F) := Nat.find_spec _

theorem least {i : ℕ} (s : Stops F i) : first F ≤ i := Nat.find_min' _ s

theorem cubic : first F ≤ Nat.card V ^ 3 := by
  obtain ⟨i,h,s⟩ := halts F
  apply (least F s).trans
  simpa [Triple,Nat.card_prod,pow_succ,Nat.mul_assoc] using h

theorem after {j : ℕ} (h : first F ≤ j) : sequence F j = finalName F :=
  unchanged (f := update) (a := dense (atom F)) (stationary (first_stable F)) h

end GIE.WL
