module

public import GIReduce.Vector.Execution.Mark
public import GIReduce.Vector.Recursion.Dispatch

@[expose] public section

/-!
# Executing a weighted step with the recorded bases

A child receives its computed basis and its commutation certificate.
For every next-step continuation the result agrees with the canonical
dialogue. The agreement also holds for the entire list of requests.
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

abbrev Detailed := Σ q : z.Input, Marking.Mark z.N z.roster q.val

def detailed := Marking.script z.N z.roster e (z.N.width W.e) z.widths.order

variable (aux : Auxiliary.Solver.{u,w} F) (next : z.N.NextWith z.roster)

def compute : ∀ q : z.Detailed, Reply z.p z.N.D z.N.hc z.roster.covers z.N.x z.N.y q.1.val
  | ⟨⟨.inl ⟨i,j,.inl g⟩,_⟩,_⟩ => z.align i j g aux
  | ⟨⟨.inl ⟨i,_,.inr (.inl q)⟩,h⟩,a⟩ =>
    ULift.up (z.N.returnChild z.p i q h a.val (next i q h a.val))
  | ⟨⟨.inl ⟨i,_,.inr (.inr (.inl q))⟩,_⟩,_⟩ => ULift.up (z.solvePair i q)
  | ⟨⟨.inl ⟨_,_,.inr (.inr (.inr q))⟩,_⟩,_⟩ => ULift.up (z.N.ambientIntersection q)
  | ⟨⟨.inr q,_⟩,_⟩ => z.N.intersection q

theorem compute_eq (q : z.Detailed) : z.compute aux next q = z.dispatch aux next q.1 := by
  rcases q with ⟨⟨⟨i,j,g|q|q|q⟩|q,h⟩,a⟩
  · rfl
  · exact congrArg (fun b => ULift.up (z.N.returnChild z.p i q h b (next i q h b))) a.property
  · rfl
  · rfl
  · rfl

theorem compute_run : (z.detailed e).run (z.compute aux next) =
    z.relaxation e (z.dispatch aux next) :=
  Marking.run z.N z.roster e (z.N.width W.e) z.widths.order
    (z.compute aux next) (z.dispatch aux next) (z.compute_eq aux next)

theorem compute_trace : ((z.detailed e).requests (z.compute aux next)).map Sigma.fst =
    z.trace e (z.dispatch aux next) :=
  Marking.requests z.N z.roster e (z.N.width W.e) z.widths.order
    (z.compute aux next) (z.dispatch aux next) (z.compute_eq aux next)

end State
end GI.Position.Batches.Mixed.Vector
