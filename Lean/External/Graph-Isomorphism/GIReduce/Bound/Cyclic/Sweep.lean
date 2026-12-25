module

public import GIReduce.Bound.Cyclic.Refine

@[expose] public section

/-!
# Finishing an intersection after one quotient comparison

The remaining comparisons range over the original cover degree.
Each acts on a cyclic image of size at most the current exponent.
This procedure never lists the quotient by the full cyclic subgroup.
-/

namespace GI.Faithful.TopQuestion.Matched

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {d : ℕ} {t : TopQuestion d} (m : Matched t)

def sweep : ℕ → Matched t
  | 0 => m
  | n+1 => (sweep n).step (n+1) (by omega)

theorem sweep_exact (n : ℕ) (z : t.Source × t.Source) :
    z ∈ answers (m.sweep n).data.answer ↔
      z ∈ answers m.data.answer ∧
        ∀ j, 0 < j → j ≤ n → t.powerTarget j z.1 = t.powerTarget j z.2 := by
  induction n with
  | zero =>
    rw [sweep]
    exact ⟨fun h => ⟨h,fun _ _ _ => by omega⟩,fun h => h.1⟩
  | succ n ih =>
    rw [sweep,step_exact,ih]
    constructor
    · rintro ⟨⟨ha,h⟩,he⟩
      refine ⟨ha,fun j hj hn => ?_⟩
      rcases hn.eq_or_lt with rfl | hl
      · exact he
      exact h _ hj (Nat.le_of_lt_succ hl)
    exact fun ⟨ha,h⟩ =>
      ⟨⟨ha,fun j hj hn => h j hj (Nat.le_succ_of_le hn)⟩,h _ (by omega) le_rfl⟩

theorem sweep_visits (n : ℕ) :
    (m.sweep n).data.visits ≤ m.data.visits + n * 2^(6*d) := by
  induction n with
  | zero => rw [sweep,Nat.zero_mul,Nat.add_zero]
  | succ n ih =>
    rw [sweep,Nat.succ_mul,← Nat.add_assoc]
    exact (step_visits _ _ _).trans (Nat.add_le_add_right ih _)

theorem sweep_length (n : ℕ) (b : GeneratorCoset (t.Source × t.Source))
    (hb : (m.sweep (n+1)).data.answer = some b) :
    b.generators.length ≤ (4 * t.points)^2 :=
  step_length (n+1) (by omega) (m.sweep n) hb

def Correct :=
  ∀ z : t.Source × t.Source, z ∈ answers m.data.answer ↔
    z.1 ∈ t.left.solutions ∧ z.2 ∈ t.right.solutions ∧ z ∈ t.matching

def finalPairs := (m.sweep (t.J.degree + 1)).data

theorem equivalent (h : m.Correct) : answers m.finalPairs.answer = answers t.tested.answer := by
  ext z
  rw [finalPairs,sweep_exact,t.tested_iff,h]
  constructor
  · rintro ⟨⟨hl,hr,_⟩,he⟩
    exact ⟨hl,hr,(t.targets _ _).mp he⟩
  rintro ⟨hl,hr,he⟩
  have hu := (t.targets _ _).mpr he
  exact ⟨⟨hl,hr,(t.mem_matching _).mpr (hu 1 (by decide) (by omega))⟩,hu⟩

def finish : t.Reply := t.finishPairs m.finalPairs

theorem finish_good (h : m.Correct) : t.Good m.finish := by
  refine ⟨?_,fun _ he => t.finish_short _ he⟩
  change answers (t.finishPairs m.finalPairs) = _
  rw [finish_exact,m.equivalent h,t.projection]

end GI.Faithful.TopQuestion.Matched
