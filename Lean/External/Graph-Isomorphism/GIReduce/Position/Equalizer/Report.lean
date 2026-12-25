module

public import GIReduce.Position.Budget.SpanPlan

@[expose] public section

/-!
# Counting the actual recursive subproblems

A failed first half skips the second one. The input of every new
subproblem is compressed by the same subgroup membership algorithm.
-/

namespace GI.Position.Equalizer

open GI.FiniteAlgebra.Transport BudgetTest

variable {H : Type*} [Group H]

structure Report (H : Type*) where
  answer : Option (GeneratorCoset H)
  visits : ℕ

def thenSolve (r : Report H) (f : GeneratorCoset H → Report H) : Report H :=
  match r.answer with
  | none => ⟨none,r.visits⟩
  | some p =>
    let s := f p
    ⟨s.answer,r.visits+s.visits⟩

def collect (l : List (Report H)) : Report H :=
  ⟨GeneratorCoset.merge (l.map Report.answer), 1+(l.map Report.visits).sum⟩

def compact (test : List H → H → Bool) (p : GeneratorCoset H) : GeneratorCoset H :=
  ⟨compressWith test p.generators,p.rep⟩

def reduce (test : List H → H → Bool) (r : Report H) : Report H :=
  ⟨shorten test r.answer,r.visits⟩

variable (test : List H → H → Bool) (ok : MembershipSpec test)

include ok in
theorem compact_exact (p : GeneratorCoset H) : (compact test p).solutions = p.solutions := by
  rw [GeneratorCoset.solutions,compact]
  simp only [listGroup_compressWith ok]
  rfl

include ok in
theorem compact_short [Finite H] (p : GeneratorCoset H) :
    2^(compact test p).generators.length ≤ Nat.card H :=
  (compressWith_order ok p.generators).trans (Subgroup.card_le_card_group _)

include ok in
theorem reduce_exact (r : Report H) : answers (reduce test r).answer = answers r.answer :=
  shorten_exact _ ok r.answer

include ok in
theorem reduce_short [Finite H] (r : Report H) : Short (reduce test r).answer :=
  shorten_limit _ ok _

theorem collect_exact (l : List (Report H)) {A : Set H}
    (h : ∀ x, (∃ r ∈ l, x ∈ answers r.answer) ↔ x ∈ A) (hc : TernaryClosed A) :
    answers (collect l).answer = A := by
  have he : (⋃ a ∈ l.map Report.answer, (GeneratorCoset.interpret a).solutions) = A := by
    ext x
    rw [Set.mem_iUnion₂,← h]
    constructor
    · rintro ⟨a,ha,hx⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact ⟨r,hr,hx⟩
    · rintro ⟨r,hr,hx⟩
      exact ⟨_,List.mem_map_of_mem hr,hx⟩
  exact (GeneratorCoset.merge_correct _ (he.symm ▸ hc)).trans he

theorem collect_visits (l : List (Report H)) {k : ℕ} (h : ∀ r ∈ l, r.visits ≤ k) :
    (collect l).visits ≤ 1+l.length*k := by
  have hk : ∀ v ∈ l.map Report.visits, v ≤ k := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    exact h r hr
  have hs := List.sum_le_length_nsmul _ _ hk
  rw [List.length_map,smul_eq_mul] at hs
  exact Nat.add_le_add_left hs _

end GI.Position.Equalizer
