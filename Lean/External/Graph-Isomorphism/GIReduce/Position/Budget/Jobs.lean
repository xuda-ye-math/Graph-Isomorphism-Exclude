module

public import GIReduce.Position.Budget.Representatives
public import GITheory.Position.Budget.Price

@[expose] public section

/-!
# One job per target row and left coset

A left coset representative can be reused across all source rows.
This list counts the actual jobs before the table is assembled.
-/

namespace GI.Position.BudgetTest

open WreathAction

universe v
variable {S : Type*} [Group S] {A X : Type v} [Group A] [DecidableEq A] [DecidableEq X]
  (f : S →* Wreath A X) (xs : List X) (t : ℕ) (s : List S)

abbrev Job (X S : Type*) := Row X × S

def jobs : List (Job X S) :=
  (rows xs t).flatMap fun r => (representatives f r s xs.length t).map (Prod.mk r)

theorem mem_jobs (r : Row X) (a : S) :
    (r,a) ∈ jobs f xs t s ↔ r ∈ rows xs t ∧ a ∈ representatives f r s xs.length t := by
  simp [jobs]

variable [Finite S] [Finite X] (hx : ∀ x, x ∈ xs) (hn : xs.length = Nat.card X)
  (hl : ∀ i, Nat.card (localMap f i).range ≤ 2^t)

include hn hl in
theorem covers (hs : listGroup s = ⊤) {r : Row X} (hr : r ∈ rows xs t) (g : S) :
    ∃ a, (r,a) ∈ jobs f xs t s ∧ a⁻¹*g ∈ kernel f r := by
  obtain ⟨a,ha,h⟩ := complete f r s _ _ hs hn hl g
  exact ⟨a,(mem_jobs _ _ _ _ _ _).mpr ⟨hr,ha⟩,h⟩

include hx hn hl in
theorem jobs_length : (jobs f xs t s).length ≤ 2^charge (Nat.card X) t := by
  let work := fun r => ((representatives f r s xs.length t).map (Prod.mk r)).length
  let k := 2^(rowLog (Nat.card X) t + t*(t+1))
  have h : ∀ x ∈ (rows xs t).map work, x ≤ k := by
    intro x h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have ha := (mem_rows xs t hx r).mp hr
    rw [hn] at ha
    rw [show work r = (representatives f r s xs.length t).length from List.length_map _]
    exact (representatives_length _ _ _ _ _).trans (price_index t f hl ha)
  rw [jobs,List.length_flatMap]
  refine (List.sum_le_length_nsmul _ _ h).trans ?_
  rw [List.length_map,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (rows_length _ _)).trans ?_
  unfold k charge
  rw [hn,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GI.Position.BudgetTest
