module

public import GIReduce.Table.Orbit.Restrict

@[expose] public section

/-!
# Combining orbit answers by intersection

For each chosen row, construct its orbit table, compute its complete
answer and intersect with the accumulator. Repeated visits to an orbit
are harmless and counted explicitly. All queries refer to the original
base and the original bound on the optional auxiliary factor.
-/

namespace GI.Tables.Orbit

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ}
    (r : Rates) (R : Numbered d s G) (t : Tables.Input G) (hd : 1 ≤ d)

abbrev Family := Fin t.rows → One.Dialogue r R t

def units (i : Fin t.rows) : ℕ :=
  t.measure R + (t.orbit R i).measure R + (s ^ 2 + 1)

def start : Answer G := shrink R (some (Tables.Input.whole R))

theorem start_exact (g : G) : g ∈ (GeneratorCoset.interpret (start R)).solutions := by
  rw [start, shrink_exact]
  exact Tables.Input.whole_mem _ _

variable {r R t} (calls : Family r R t)

def step (i : Fin t.rows) (acc : Answer G) : One.Dialogue r R t :=
  .charge (units R t i * t.measure R ^ r.operation) ((calls i).bind fun z =>
    Pair.meet R hd r t acc (shrink R z))

def loop : List (Fin t.rows) → Answer G → One.Dialogue r R t
  | [], acc => .done acc
  | i :: is, acc => (step hd calls i acc).bind (loop is)

def combine : One.Dialogue r R t :=
  .charge (t.measure R * t.measure R ^ r.operation)
    (loop hd calls (List.finRange t.rows) (start R))

variable (f : ∀ q : r.Request R t, q.val.Reply)

def Valid (p : One.Dialogue r R t) :=
  ∀ q ∈ p.requests f, q.val.Good s (f q)

def Correct :=
  ∀ i, Valid f (calls i) → (t.orbit R i).Good s ((calls i).run f)

theorem valid_bind (p : One.Dialogue r R t) (k : Answer G → One.Dialogue r R t) :
    Valid f (p.bind k) ↔ Valid f p ∧ Valid f (k (p.run f)) := by
  rw [Valid, Query.requests_bind, List.forall_mem_append]
  rfl

theorem step_exact (hc : Correct calls f) (i : Fin t.rows) (acc : Answer G)
    (h : Valid f (step hd calls i acc)) :
    Exact ((step hd calls i acc).run f)
      ((GeneratorCoset.interpret acc).solutions ∩ (t.orbit R i).solutions) := by
  let k := fun z => Pair.meet R hd r t acc (shrink R z)
  have hv := (valid_bind f (calls i) k).mp h
  have hm := Pair.correct R hd r t f acc (shrink R ((calls i).run f)) hv.2
  rw [shrink_exact, (hc i hv.1).1] at hm
  rw [step, Query.run, Query.run_bind]
  exact hm

theorem step_compact (i : Fin t.rows) (acc : Answer G) :
    Compact s ((step hd calls i acc).run f) := by
  rw [step, Query.run, Query.run_bind]
  exact Pair.compact _ _ _ _ _ _ _

theorem loop_compact (is : List (Fin t.rows)) (acc : Answer G) (ha : Compact s acc) :
    Compact s ((loop hd calls is acc).run f) := by
  induction is generalizing acc with
  | nil => exact ha
  | cons i is ih =>
    rw [loop, Query.run_bind]
    exact ih _ (step_compact _ _ _ _ _)

theorem loop_exact (hc : Correct calls f) (is : List (Fin t.rows)) (acc : Answer G)
    (h : Valid f (loop hd calls is acc)) (g : G) :
    g ∈ (GeneratorCoset.interpret ((loop hd calls is acc).run f)).solutions ↔
      g ∈ (GeneratorCoset.interpret acc).solutions ∧ ∀ i ∈ is, g ∈ (t.orbit R i).solutions := by
  induction is generalizing acc with
  | nil => simp only [loop, Query.run, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
  | cons i is ih =>
    rw [loop, valid_bind] at h
    rw [loop, Query.run_bind, ih _ h.2, show _ = _ from step_exact hd calls f hc i acc h.1]
    rw [Set.mem_inter_iff, List.forall_mem_cons, and_assoc]

theorem correct (hc : Correct calls f) (h : Valid f (combine hd calls)) :
    t.Good s ((combine hd calls).run f) := by
  constructor
  · ext g
    rw [combine, Query.run, loop_exact hd calls f hc _ _ h, and_iff_right (start_exact R g)]
    exact (show (∀ i ∈ List.finRange t.rows, g ∈ (t.orbit R i).solutions) ↔
        ∀ i, g ∈ (t.orbit R i).solutions from
      ⟨fun h i => h i (List.mem_finRange _), fun h i _ => h i⟩).trans (t.all_orbits R g)
  · exact loop_compact hd calls f _ _ (shrink_compact R _)

end GI.Tables.Orbit
