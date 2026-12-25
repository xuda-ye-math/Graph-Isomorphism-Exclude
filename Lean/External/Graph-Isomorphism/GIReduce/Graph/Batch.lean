module

public import GIReduce.Graph.String

@[expose] public section

/-!
# Finite batches of dependent graph requests

A batch materializes a table of answers once. Later lookups refer to the
returned table. The accounting is the concatenation of the requests of
the individual entries.
-/

noncomputable section

namespace GI.Graph

open Classical

variable {d : ℕ} {I : Type} {B : I → Type} (p : ∀ i, Plan d (B i))

def collect : (xs : List I) → Plan d (∀ i, i ∈ xs → B i)
  | [] => .done (fun _ h => False.elim (List.not_mem_nil h))
  | x :: xs =>
    (p x).bind fun a =>
    (collect xs).bind fun b =>
    .done fun i h => if e : x = i then e ▸ a else b i ((List.mem_cons.mp h).resolve_left (Ne.symm e))

variable (solver : StringSolver d)

theorem collect_run (xs : List I) (i : I) (hi : i ∈ xs) :
    (collect p xs).run solver i hi = (p i).run solver := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [collect, Query.run_bind, Query.run_bind, Query.run]
    by_cases e : x = i
    · subst i
      simp
    · rw [dite_eq_right e]
      exact ih _

theorem collect_count (xs : List I) {b : ℕ}
    (h : ∀ i, ((p i).requests solver).length ≤ b) :
    ((collect p xs).requests solver).length ≤ xs.length * b := by
  induction xs with
  | nil => simp [collect, Query.requests]
  | cons x xs ih =>
    rw [collect, Query.requests_bind, Query.requests_bind, Query.requests,
      List.append_nil, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem mem_collect_requests (xs : List I) (q : Request d) :
    q ∈ (collect p xs).requests solver ↔ ∃ i ∈ xs, q ∈ (p i).requests solver := by
  induction xs with
  | nil => simp [collect, Query.requests]
  | cons x xs ih =>
    rw [collect, Query.requests_bind, Query.requests_bind, Query.requests,
      List.append_nil, List.mem_append, ih]
    simp

variable [Finite I]

def batch : Plan d (∀ i, B i) :=
  (collect p (elements I)).bind fun t => .done (fun i => t i (mem_elements _))

@[simp] theorem batch_run (i : I) : (batch p).run solver i = (p i).run solver := by
  rw [batch, Query.run_bind, Query.run, collect_run]

theorem batch_count {b : ℕ} (h : ∀ i, ((p i).requests solver).length ≤ b) :
    ((batch p).requests solver).length ≤ Nat.card I * b := by
  rw [batch, Query.requests_bind, Query.requests, List.append_nil, ← length_elements]
  exact collect_count _ _ _ h

theorem mem_batch_requests (q : Request d) :
    q ∈ (batch p).requests solver ↔ ∃ i, q ∈ (p i).requests solver := by
  rw [batch, Query.requests_bind, Query.requests, List.append_nil, mem_collect_requests]
  simp

theorem findSome_none_iff {X Y : Type*} (xs : List X) (f : X → Option Y) :
    xs.findSome? f = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x <;> simp [List.findSome?, h, ih]

end GI.Graph
