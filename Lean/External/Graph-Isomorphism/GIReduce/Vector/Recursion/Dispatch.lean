module

public import GIReduce.Vector.Recursion.Auxiliary
public import GIReduce.Vector.Recursion.Product
public import GIReduce.Position.Batches.Mixed.Compute

@[expose] public section

/-!
# Executing the five kinds of question

Only the span request goes to the auxiliary service. The vector
request goes down by a nonempty batch. All three intersection
requests are answered by the position equalizer.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable (aux : Auxiliary.Solver.{u,w} F) (next : z.N.NextWith z.roster)

def dispatch : z.Responses
  | ⟨.inl ⟨i,j,.inl g⟩,_⟩ => z.align i j g aux
  | ⟨.inl ⟨i,_,.inr (.inl q)⟩,h⟩ =>
    let a := z.N.canonical z.p i q
    ULift.up (z.N.returnChild z.p i q h a (next i q h a))
  | ⟨.inl ⟨i,_,.inr (.inr (.inl q))⟩,_⟩ => ULift.up (z.solvePair i q)
  | ⟨.inl ⟨_,_,.inr (.inr (.inr q))⟩,_⟩ => ULift.up (z.N.ambientIntersection q)
  | ⟨.inr q,_⟩ => z.N.intersection q

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable [Finite F] (ops : Operations.{u} P F)

def step : z.N.Result := z.done e (z.dispatch aux next) ops

def solve (z : State.{u} G P F W) : z.N.Result :=
  z.step aux (fun i q h a => solve (z.descend i q h a)) e ops
termination_by z.N.degree
decreasing_by exact z.smaller i q h a

def down : z.N.NextWith z.roster :=
  fun i q h a => (z.descend i q h a).solve aux e ops

def resolve := z.dispatch aux (z.down aux e ops)

theorem solved :
    z.solve aux e ops = z.done e (z.resolve aux e ops) ops :=
  solve.eq_1 _ _ _ _

end State
end GI.Position.Batches.Mixed.Vector
