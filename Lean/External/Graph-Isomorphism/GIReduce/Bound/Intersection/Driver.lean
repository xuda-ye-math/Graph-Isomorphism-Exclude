module

public import GIReduce.Query
public import GITheory.Bound.Intersection.Recurrence
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# I4. Executing an adaptive faithful reduction

The dialogue may ask the next question after inspecting earlier answers. The
driver evaluates each occurrence once and records its subtree in request order.
Replies can be indexed by the input and can carry correctness proofs. The
cost theorem is about these charged dialogues. Realizing the charges by a RAM
program is a separate obligation.
-/

namespace GI.Faithful

universe u v w

structure Result (α : Type v) where
  answer : α
  tree : Tree

/-- The local work and the ordered child executions of a single dialogue. -/
structure Batch (α : Type v) where
  answer : α
  fee : ℕ
  children : List Tree

namespace Batch

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}

def collect (solve : ∀ q, Result (Reply q)) : Query Reply α → Batch α
  | .done a => ⟨a, 0, []⟩
  | .charge w p =>
    let t := collect solve p
    ⟨t.answer, w + t.fee, t.children⟩
  | .ask q k =>
    let r := solve q
    let t := collect solve (k r.answer)
    ⟨t.answer, t.fee, r.tree :: t.children⟩

theorem collect_spec (solve : ∀ q, Result (Reply q)) (p : Query Reply α) :
    let f := fun q => (solve q).answer
    collect solve p =
      ⟨p.run f, p.localCost f, (p.requests f).map (fun q => (solve q).tree)⟩ := by
  induction p <;> simp_all [collect, Query.run, Query.localCost, Query.requests]

def finish (s : ℕ) (t : Batch α) : Result α :=
  ⟨t.answer, .node s t.fee t.children.length t.children.get⟩

theorem finish_cost (s : ℕ) (t : Batch α) :
    (t.finish s).tree.cost = t.fee + (t.children.map Tree.cost).sum := by
  rw [finish, Tree.cost, ← Fin.sum_ofFn]
  congr 2
  exact List.ofFn_getElem_eq_map t.children Tree.cost

end Batch

/-- The permutation degree is a property of the compressed faithful input. -/
structure Layout (Q : Type u) where
  sc : Scales
  degree : Q → ℕ

namespace Layout

variable {Q : Type u} (L : Layout Q)

/-- Only candidates accepted by all three integer tests are recursive calls. -/
abbrev Child (x : Q) := {y : Q // route L.sc.P (L.degree x) (L.degree y) = .recurse}

theorem child_lt {x : Q} (y : L.Child x) : L.degree y.val < L.degree x :=
  recursive_lt y.property

end Layout

/-- A finite dialogue, including all direct tests and pullbacks, for one input. -/
structure Driver {Q : Type u} (L : Layout Q) (Reply : Q → Type v) where
  step (x : Q) : Query (fun y : L.Child x => Reply y.val) (Reply x)

namespace Driver

variable {Q : Type u} {L : Layout Q} {Reply : Q → Type v} (D : Driver L Reply)

/-- Termination follows from the locally checked child guard. -/
def solve (x : Q) : Result (Reply x) :=
  (Batch.collect (fun y : L.Child x => solve y.val) (D.step x)).finish (L.degree x)
termination_by L.degree x
decreasing_by exact L.child_lt y

def service (x : Q) (y : L.Child x) : Reply y.val := (D.solve y.val).answer

theorem solve_eq (x : Q) :
    D.solve x = (Batch.finish (L.degree x)
      ⟨(D.step x).run (D.service x), (D.step x).localCost (D.service x),
        ((D.step x).requests (D.service x)).map (fun y => (D.solve y.val).tree)⟩) := by
  rw [solve, Batch.collect_spec]
  rfl

theorem answer_eq (x : Q) : (D.solve x).answer = (D.step x).run (D.service x) := by
  rw [solve_eq]
  rfl

theorem degree_eq (x : Q) : (D.solve x).tree.degree = L.degree x := by
  rw [solve_eq]
  rfl

/-- Every occurrence in an adaptive request list contributes once. -/
theorem cost_eq (x : Q) :
    (D.solve x).tree.cost = (D.step x).localCost (D.service x) +
      (((D.step x).requests (D.service x)).map fun y => (D.solve y.val).tree.cost).sum := by
  rw [solve_eq, Batch.finish_cost]
  simp only [List.map_map, Function.comp_def]

/-- The hypothesis concerns only a single dialogue with arbitrary valid replies.
There is no hypothesis on the cost of obtaining any such reply. -/
def Priced (a b e k : ℕ) : Prop :=
  ∀ (x : Q) (f : ∀ y : L.Child x, Reply y.val),
    ((D.step x).requests f).length ≤ L.sc.P ^ a * (L.degree x + 2) ^ b ∧
      (D.step x).localCost f ≤ L.sc.F ^ e * (L.degree x + 2) ^ k

variable {a b e k : ℕ}

theorem accounting (hp : D.Priced a b e k) (x : Q) :
    (D.solve x).tree.Branches L.sc.P a b ∧ (D.solve x).tree.Local (L.sc.F ^ e) k := by
  induction h : L.degree x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have hc (y : L.Child x) := ih (L.degree y.val) (by rw [← h]; exact L.child_lt y) y.val rfl
    have hbill := hp x (D.service x)
    rw [solve_eq, Batch.finish, Tree.Branches, Tree.Local]
    constructor
    · refine ⟨by simpa only [List.length_map] using hbill.1, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      let y := ((D.step x).requests (D.service x))[i.val]' (by simpa using i.isLt)
      refine ⟨?_, (hc y).1⟩
      rw [degree_eq]
      exact y.property
    · refine ⟨hbill.2, fun i => ?_⟩
      rw [List.get_eq_getElem, List.getElem_map]
      exact (hc _).2

theorem cost_bound (hp : D.Priced a b e k) (x : Q) :
    (D.solve x).tree.cost ≤ Budget 1 e (k + 1 + 4 * (2 * (a + b))) (L.degree x) L.sc.d := by
  have h := D.accounting hp x
  simpa only [degree_eq] using Tree.cost_le_budget h.1 h.2

end Driver

end GI.Faithful
