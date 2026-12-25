module

public import GIReduce.Bound.LogSquared.Cyclic.Numbering
public import GIReduce.Bound.Cyclic.Quotient

@[expose] public section

/-!
# One charged test, with the original paired generators retained

A node whose coset is empty makes no string call. Otherwise a single
short binary question suffices. The visit field counts these questions.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful GI.Faithful.Window GI.FiniteAlgebra.Transport

structure Block where
  fee : ℕ
  solve (d : ℕ) (q : Task) : q.n ≤ d^2 → q.gens.length ≤ q.n^2 → q.Reply
  valid (d : ℕ) (q : Task) (hn : q.n ≤ d^2) (hg : q.gens.length ≤ q.n^2) :
    q.Valid (solve d q hn hg)

variable {d : ℕ} (B : Block) (t : TopQuestion d) (m p : ℕ) (hp : p.Prime)
    (u : t.Pairs) (h : answers u.answer ⊆ aligned t m)

def step : t.Pairs :=
  match he : u.answer with
  | none => ⟨none,u.visits⟩
  | some a =>
    have ha : a.solutions ⊆ aligned t m := by rw [he] at h; exact h
    let E := numbering m p t hp
    let q := ask t m p E a ha
    let r := B.solve d q (count_le m p t hp) (Filter.small _ _ _)
    ⟨restore t m p E a ha r,u.visits+1⟩

theorem step_exact (y : t.Source × t.Source) :
    y ∈ answers (step B t m p hp u h).answer ↔
      y ∈ answers u.answer ∧ t.powerTarget (m*p) y.1 = t.powerTarget (m*p) y.2 := by
  unfold step
  split
  · rename_i he
    rw [he]
    exact ⟨fun hh => hh.elim,fun hh => hh.1⟩
  · rename_i a he
    conv_rhs => rw [he]
    have ha : a.solutions ⊆ aligned t m := by rw [he] at h; exact h
    exact exact_result t m p (numbering m p t hp) a ha (B.valid _ _ _ _) y

theorem step_length {z} (hz : (step B t m p hp u h).answer = some z) :
    z.generators.length ≤ (t.points+t.points)^2 := by
  unfold step at hz
  split at hz
  · contradiction
  · exact short _ _ _ _ _ _ hz

theorem step_visits : (step B t m p hp u h).visits ≤ u.visits+1 := by
  unfold step
  split
  · exact Nat.le_succ _
  · exact le_rfl

end GI.LogSquared.Cyclic
