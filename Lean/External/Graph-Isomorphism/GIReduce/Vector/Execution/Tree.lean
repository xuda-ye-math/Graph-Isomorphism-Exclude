module

public import GIReduce.Vector.Execution.Execute
public import GIReduce.Vector.Recursion.Transport

@[expose] public section

/-!
# The executed weighted tree

Read the child of every recursive occurrence from its computed
basis. Discarding the annotations preserves order and multiplicity
and hence preserves both total counts.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

def issued : z.Detailed → Option (State.{u} G P F W)
  | ⟨⟨.inl ⟨i,_,.inr (.inl q)⟩,h⟩,a⟩ => some (z.descend i q h a.val)
  | _ => none

theorem issued_eq : z.issued = z.follow ∘ Sigma.fst := by
  funext p
  rcases p with ⟨⟨⟨i,j,q|q|q|q⟩|q,h⟩,a⟩
  · rfl
  · exact congrArg (fun b => some (z.descend i q h b)) a.property
  all_goals rfl

variable (aux : Auxiliary.Solver.{u,w} F) [Finite F] (ops : Operations.{u} P F)

def calls := (z.logbook e aux ops).filterMap z.issued

theorem calls_eq : z.calls e aux ops = z.children e (z.resolve aux e ops) := by
  rw [calls,issued_eq,← List.filterMap_map,z.logbook_eq]
  rfl

def replay {A : Type*} (r : A → ℕ) (old new : A → List A)
    (hs : ∀ x, ∀ y ∈ old x, r y < r x) (h : ∀ x, new x = old x) : Selection.Tree A where
  rank := r
  next := new
  smaller x y hy := hs x y ((h x) ▸ hy)

private theorem replay_eq {A : Type*} (r : A → ℕ) (old new : A → List A)
    (hs : ∀ x, ∀ y ∈ old x, r y < r x) (h : ∀ x, new x = old x) :
    replay r old new hs h = ⟨r,old,hs⟩ := by
  have he := funext h
  subst new
  rfl

def executedTree : Selection.Tree (State.{u} G P F W) :=
  replay (fun x => x.N.degree) (fun x => x.children e (x.resolve aux e ops))
    (fun x => x.calls e aux ops) (fun x => x.child_degree e (x.resolve aux e ops))
    (fun x => x.calls_eq e aux ops)

theorem executedTree_eq : executedTree (W := W) (G := G) e aux ops =
    tree e (fun x => x.resolve aux e ops) := by
  unfold executedTree tree
  exact replay_eq (fun x : State.{u} G P F W => x.N.degree)
    (fun x => x.children e (x.resolve aux e ops)) (fun x => x.calls e aux ops)
    (fun x => x.child_degree e (x.resolve aux e ops)) (fun x => x.calls_eq e aux ops)

def executedVisits := (executedTree e aux ops).total (fun _ => 1) z
def executedRequests := (executedTree e aux ops).total (fun x => x.expense e aux ops) z

theorem executedVisits_eq : z.executedVisits e aux ops = z.visits aux e ops := by
  rw [executedVisits,executedTree_eq e aux ops]
  rfl

theorem executedRequests_eq : z.executedRequests e aux ops = z.work aux e ops := by
  have he := funext fun x : State.{u} G P F W => x.expense_eq e aux ops
  rw [executedRequests,executedTree_eq e aux ops,he]
  rfl

end State
end GI.Position.Batches.Mixed.Vector
