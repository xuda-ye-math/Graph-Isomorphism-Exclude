module

public import GIReduce.Position.Batches.Mixed.Dispatch

@[expose] public section

/-!
# The recursive ordinary mixed solver

Every vector request is discharged by a recursive call. Termination
uses the number of retained positions and holds for every admissible
choice of covers. The remaining service is solvable linear transport.
The solution predicate is independent of the coefficient basis.
-/

noncomputable section

namespace GI.Position.Batches.Mixed

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ}
  [Group G] [DecidableEq ι] [Field F]

structure Recipe (G : Type) (ι : Type v) (P : Type) (F : Type w) (t : ℕ)
    [Group G] [DecidableEq ι] [Field F] where
  cover : ∀ N : Node.{u} G ι P F t, N.Cover
  basis : ∀ (N : Node.{u} G ι P F t) (C : N.Cover), N.BasisAt C

namespace Recipe

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
  (r : Recipe.{u} G ι P F t) (N : Node.{u} G ι P F t)

abbrev down (i : (r.cover N).p.Index) (q : N.Vector (r.cover N).p i)
    (h : N.Valid (r.cover N).p i q) :=
  N.child (r.cover N).p i q h (r.basis N (r.cover N) i q h)

theorem decrease (i : (r.cover N).p.Index) (q : N.Vector (r.cover N).p i)
    (h : N.Valid (r.cover N).p i q) : (r.down N i q h).degree < N.degree :=
  N.decreases (r.cover N) i

variable [Finite F] (ops : Operations.{u} P F)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  (ht : 0 < t)

def solve (N : Node.{u} G ι P F t) (hd : N.degree ≤ 2^t) : N.Result :=
  N.step (r.cover N) ops (r.basis N (r.cover N))
    (fun i q h => solve (r.down N i q h) ((r.decrease N i q h).le.trans hd)) e ht hd
termination_by N.degree
decreasing_by exact r.decrease _ _ _ _

def answer (hd : N.degree ≤ 2^t) : Option (GeneratorCoset N.L) :=
  (r.solve ops e ht N hd).answer

theorem answer_exact (hd : N.degree ≤ 2^t) :
    answers (r.answer N ops e ht hd) = mixedSet (N.D.action.comap N.η) N.C N.x N.y :=
  (r.solve ops e ht N hd).sound

theorem answer_short (hd : N.degree ≤ 2^t) :
    BudgetTest.Short (r.answer N ops e ht hd) :=
  (r.solve ops e ht N hd).short

end Recipe
end GI.Position.Batches.Mixed
