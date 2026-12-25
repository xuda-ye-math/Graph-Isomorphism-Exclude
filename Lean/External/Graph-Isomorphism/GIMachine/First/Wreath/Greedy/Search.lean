module

public import GIMachine.First.Parent.Locate
public import GIMachine.First.Wreath.LeftWord

@[expose] public section

/-!
# Reading the first available matching column

The candidate index is a slot in the current permutation. Only
positions from the current row onward can be chosen. A failed
search returns the arity as a sentinel.
-/

namespace GI.RAM.First.Blocks.Greedy

open Formula

def gate (i : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  if i - j = 0 then f j else 0

def choose (q i : ℕ) (f : ℕ → ℕ) := Parent.locate q (gate i f) 1

theorem gate_eq {i j : ℕ} {f : ℕ → ℕ} :
    gate i f j = 1 ↔ i ≤ j ∧ f j = 1 := by
  by_cases h : i ≤ j
  · simp [gate,Nat.sub_eq_zero_of_le h,h]
  · simp [gate,Nat.sub_eq_zero_iff_le,h]

theorem choose_miss {q i : ℕ} {f : ℕ → ℕ} (h : ∀ j, i ≤ j → j < q → f j ≠ 1) :
    choose q i f = q := by
  have zero (x : ℕ) (hx : x ∈ Finset.range q) : Parent.hits (gate i f) 1 (x+1) = 0 := by
    rw [Parent.hits_zero]
    intro j hj he
    obtain ⟨hij,hit⟩ := gate_eq.mp he
    exact h j hij (lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) (Finset.mem_range.mp hx)) hit
  unfold choose Parent.locate
  calc
    _ = ∑ _x ∈ Finset.range q, 1 := Finset.sum_congr rfl
      (fun x hx => ite_eq_left (zero x hx))
    _ = q := by simp

theorem choose_hit {q i : ℕ} {f : ℕ → ℕ} (j : Fin q) (hij : i ≤ j.val)
    (hit : f j.val = 1) (first : ∀ k, i ≤ k → k < j.val → f k ≠ 1) :
    choose q i f = j.val := by
  apply Parent.locate_first j (gate_eq.mpr ⟨hij,hit⟩)
  intro k hk he
  obtain ⟨lo,e⟩ := gate_eq.mp he
  exact first k lo hk e

theorem mem_remaining {q i : ℕ} (j : Fin q) :
    j ∈ (List.finRange q).drop i ↔ i ≤ j.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k,_,e⟩
    rw [← e,List.getElem_finRange]
    exact Nat.le_add_right i k
  · intro h
    refine ⟨j.val-i,by rw [List.length_finRange]; omega,?_⟩
    rw [List.getElem_finRange]
    exact Fin.ext (Nat.add_sub_of_le h)

theorem choose_none {q i : ℕ} {f : ℕ → ℕ} {g : Fin q → Bool}
    (same : ∀ j : Fin q, f j.val = 1 ↔ g j)
    (h : ((List.finRange q).drop i).find? g = none) : choose q i f = q := by
  apply choose_miss
  intro k lo hi he
  let j : Fin q := ⟨k,hi⟩
  exact List.find?_eq_none.mp h j ((mem_remaining j).mpr lo) ((same j).mp he)

theorem choose_some {q i : ℕ} {f : ℕ → ℕ} {g : Fin q → Bool} {j : Fin q}
    (same : ∀ k : Fin q, f k.val = 1 ↔ g k)
    (h : ((List.finRange q).drop i).find? g = some j) : choose q i f = j.val := by
  have lo := (mem_remaining j).mp (List.mem_of_find?_eq_some h)
  obtain ⟨hit,as,bs,e,miss⟩ := List.find?_eq_some_iff_append.mp h
  apply choose_hit j lo ((same j).mpr hit)
  intro k hk lt he
  let y : Fin q := ⟨k,lt.trans j.isLt⟩
  have mem : y ∈ (List.finRange q).drop i := (mem_remaining y).mpr hk
  have ordered : ((List.finRange q).drop i).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange q).drop
  rw [e,List.pairwise_append] at ordered
  rw [e,List.mem_append,List.mem_cons] at mem
  rcases mem with left | eq | right
  · have hn := miss y left
    rw [(same y).mp he] at hn
    contradiction
  · exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  · exact (not_lt_of_ge (Nat.le_of_lt lt)) ((List.pairwise_cons.mp ordered.2.1).1 y right)

theorem choose_num {α : Type} {Γ : Context α} {q i : α → ℕ} {f : α → ℕ → ℕ}
    (hq : Num Γ q) (hi : Num Γ i) (hf : Num Γ.bind (fun z => f z.1 z.2)) :
    Num Γ (fun x => choose (q x) (i x) (f x)) := by
  have gated := (hi.lift.sub (Num.index Γ)).iteEq (Num.const _ 0) hf (Num.const _ 0)
  have hit := gated.under.iteEq (Num.const _ 1) (Num.const _ 1) (Num.const _ 0)
  have count := Num.sum' ((Num.index Γ).add (Num.const _ 1)) hit
  exact Num.sum' hq (count.iteEq (Num.const _ 0) (Num.const _ 1) (Num.const _ 0))

end GI.RAM.First.Blocks.Greedy
