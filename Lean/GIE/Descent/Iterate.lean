module

public import GIE.Descent.State

@[expose] public section

/-! # A strict refinement increases the binary logarithm of the index -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv
open GIE.Records (Weighted)

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open scoped Classical

namespace Node

variable {q : Task} (n : Node q) (p : Provider) (S : CoprimeSolver)

def gap (h : ¬ n.done) : Gap :=
  ⟨q.b,q.theta,n.gens,lt_of_le_not_ge n.large (fun u => h (.inr u))⟩

theorem has (h : ¬ n.done) : n.fiber.answer.isSome :=
  Option.isSome_iff_ne_none.mpr (fun e => h (.inl e))

def step (h : ¬ n.done) : Step where
  b := q.b
  gens := n.gens
  s := p.mark (n.gap h)
  X := q.X
  Y := q.Y
  z := n.fiber.answer.get (n.has h)
  left := q.left
  right := q.right
  parent := by
    have a := n.fiber.exact
    conv at a => lhs; arg 1; rw [← Option.some_get (n.has h)]
    exact a

theorem next_eq (h : ¬ n.done) :
    listGroup (G := Map q.b) ((n.step p h).next S) = (p.mark (n.gap h)).fixes :=
  ((n.step p h).next_spec S).2

def descend (h : ¬ n.done) : Node q where
  gens := (n.step p h).next S
  short := ((n.step p h).next_spec S).1
  large := by
    rw [n.next_eq p S h]
    exact p.contains (n.gap h)
  fiber := ((n.step p h).solve S).ofEq (by rw [n.next_eq p S h]; rfl)

theorem increase (h : ¬ n.done) : n.depth < (n.descend p S h).depth := by
  have e : listGroup (n.descend p S h).gens = (p.mark (n.gap h)).fixes := n.next_eq p S h
  unfold depth
  rw [e]
  exact GI.Quartic.log_index_drop (p.strict (n.gap h))

def advance : Node q := if h : n.done then n else n.descend p S h

theorem progress (h : ¬ (n.advance p S).done) (i : ℕ) (hi : ¬ n.done → i ≤ n.depth) :
    i+1 ≤ (n.advance p S).depth := by
  by_cases u : n.done
  · exact (h (by rwa [advance,dite_eq_left u])).elim
  rw [advance,dite_eq_right u]
  exact Nat.lt_of_le_of_lt (hi u) (n.increase p S u)

end Node

namespace Task

variable (q : Task) (p : Provider) (S : CoprimeSolver)

def chain : ℕ → Node q
  | 0 => q.start
  | i+1 => (chain i).advance p S

theorem growth (i : ℕ) : ¬ (q.chain p S i).done → i ≤ (q.chain p S i).depth := by
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    rw [chain]
    exact fun h => Node.progress _ _ _ h i ih

def count := q.b*q.b+1

theorem terminal : (q.chain p S q.count).done := by
  by_contra e
  exact Nat.not_succ_le_self _ ((q.growth p S q.count e).trans (Node.depth_le _))

def result : Fiber q.solution (q.b*q.b) where
  answer := (q.chain p S q.count).fiber.answer
  exact := Node.finished _ (q.terminal p S)
  short := (q.chain p S q.count).fiber.short

end Task

end GIE.Descent
