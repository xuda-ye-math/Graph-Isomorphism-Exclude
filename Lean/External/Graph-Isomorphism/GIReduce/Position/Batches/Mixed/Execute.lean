module

public import GIReduce.Position.Batches.Mixed.Compute
public import GIReduce.Position.Batches.Mixed.Work

@[expose] public section

/-!
# Recursive execution with bases from the issued jobs

The implementation accepts just a cover rule, operations and input
bases. Both its result and its complete request list agree with the
semantic recursion parameterised by the same covers and canonical
coefficient bases.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open Module

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F]

abbrev CoverRule (G : Type) (ι : Type v) (P : Type) (F : Type w) (t : ℕ)
    [Group G] [DecidableEq ι] [Field F] :=
  ∀ N : Node.{u} G ι P F t, N.Cover

namespace CoverRule

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F]
  (r : CoverRule.{u} G ι P F t)

def recipe : Recipe.{u} G ι P F t where
  cover := r
  basis N C := N.defaults C

variable [Finite G] [Finite F] (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t)

def execute (N : Node.{u} G ι P F t) (hd : N.degree ≤ 2^t) : N.Result :=
  N.updated (r N) ops e
    (fun i q h b => execute (N.child (r N).p i q h b)
      ((N.decreases (r N) i).le.trans hd)) ht hd
termination_by N.degree
decreasing_by exact N.decreases (r N) i

theorem execute_eq (N : Node.{u} G ι P F t) (hd : N.degree ≤ 2^t) :
    execute r ops e ht N hd = (recipe r).solve ops e ht N hd := by
  rw [execute,Recipe.solve,Node.updated_eq]
  apply congrArg (fun next => N.step (r N) ops (N.defaults (r N)) next e ht hd)
  funext i q h
  exact execute_eq (N.child (r N).p i q h (N.defaults (r N) i q h)) _
termination_by N.degree
decreasing_by exact N.decreases (r N) i

variable (z : BoundedNode.{u} G ι P F t)

def recurse : z.val.NextWith (r z.val) :=
  fun i q h b => execute r ops e ht (z.val.child (r z.val).p i q h b)
    ((z.val.decreases (r z.val) i).le.trans z.property)

theorem next_eq :
    z.val.nextDefault (r z.val) (recurse r ops e ht z) = (recipe r).next ops e ht z := by
  funext i q h
  exact execute_eq r ops e ht _ _

def scanned : List (z.val.Detailed (r z.val)) :=
  (z.val.program (r z.val) e).requests (z.val.compute (r z.val) (recurse r ops e ht z))

theorem scanned_eq :
    (scanned r ops e ht z).map Sigma.fst = ((recipe r).trace ops e ht z).map Subtype.val := by
  rw [scanned,Node.compute_trace,next_eq]
  rfl

end CoverRule
end GI.Position.Batches.Mixed
