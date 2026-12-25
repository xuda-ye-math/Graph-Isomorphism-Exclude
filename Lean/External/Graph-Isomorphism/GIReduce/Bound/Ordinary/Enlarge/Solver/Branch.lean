module

public import GIReduce.Query
public import GITheory.Bound.Tasks.Path

@[expose] public section

/-!
# Finite adaptive recursion on structural tasks

Edges may run between ordinary, preliminary and vector tasks.
In particular V to V uses the secondary dimension and V to R
need not strictly reduce the primary rank. Each child carries
its own reply type, so no default reply or timeout is needed.
-/

namespace GI.Tasks

universe u v w i k

structure Branch where
  Node : Type u
  Child : Node → Type v
  next : ∀ x, Child x → Node
  Reply : Node → Type w
  Good : ∀ x, Reply x → Prop
  label : Node → Label
  mass : Node → ℝ
  positive : ∀ x, 1 ≤ mass x
  step : ∀ x q, Label.Step (label (next x q)) (label x)

namespace Branch

variable (B : Branch.{u,v,w}) {E : Type i} (Response : E → Type k)

def Earlier (y x : B.Node) : Prop := Label.Step (B.label y) (B.label x)

theorem wellFounded : WellFounded B.Earlier :=
  InvImage.wf B.label Label.step_wellFounded

abbrev Calls (x : B.Node) := ∀ q : B.Child x, Query Response (B.Reply (B.next x q))

/-- The list records every occurrence, in particular repeated calls. -/
structure Program where
  expand : ∀ x, B.Calls Response x → Query Response (B.Reply x)
  visits : ∀ x, B.Calls Response x → (∀ q, Response q) → List (B.Child x)

namespace Program

variable {B Response} (P : B.Program Response) (x : B.Node) (f : ∀ q, Response q)

noncomputable def execute : ∀ x, Query Response (B.Reply x) :=
  B.wellFounded.fix fun x go => P.expand x (fun q => go (B.next x q) (B.step x q))

noncomputable def «recall» : B.Calls Response x := fun q => P.execute (B.next x q)

theorem unfold_execute : P.execute x = P.expand x (P.recall x) :=
  WellFounded.fix_eq _ _ _

noncomputable def trace := P.visits x (P.recall x) f

noncomputable def count (f : ∀ q, Response q) : B.Node → ℕ :=
  B.wellFounded.fix fun x go => 1 + ((P.trace x f).map
    (fun q => go (B.next x q) (B.step x q))).sum

theorem unfold_count :
    P.count f x = 1 + ((P.trace x f).map (fun q => P.count f (B.next x q))).sum :=
  WellFounded.fix_eq _ _ _

theorem count_pos : 0 < P.count f x := by
  rw [P.unfold_count]
  exact Nat.add_pos_left (by decide) _

def Valid (ok : ∀ q, Response q → Prop) {α : Type w} (p : Query Response α) : Prop :=
  ∀ q ∈ p.requests f, ok q (f q)

def Correct (ok : ∀ q, Response q → Prop) : Prop :=
  ∀ x (r : B.Calls Response x) (f : ∀ q, Response q),
    Valid f ok (P.expand x r) →
    (∀ q ∈ P.visits x r f, Valid f ok (r q) → B.Good (B.next x q) ((r q).run f)) →
    B.Good x ((P.expand x r).run f)

theorem correct {ok : ∀ q, Response q → Prop} (h : P.Correct ok) :
    Valid f ok (P.execute x) → B.Good x ((P.execute x).run f) := by
  induction x using B.wellFounded.induction with
  | h x ih =>
    rw [P.unfold_execute]
    exact fun hf => h x _ f hf (fun q _ => ih _ (B.step x q))

end Program

end Branch

end GI.Tasks
