module

public import GIReduce.Bound.Enumeration.Ordinary.Schedule
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Model

@[expose] public section

/-!
# Structural services for the enumeration solver

The small-order procedure and the late comparison retain their
original implementations. The top service receives the coordinate
solver selected for all exact ordinary frames.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

variable {β : ℕ} [GI.Enumeration.Cells β]

def ready (t : Raised.Plan) := Coverage.plan t (compareRate t) (Top.rules t.rates)

theorem ready_bounds (t : Raised.Plan) :
    Bounds (ready t) (Coverage.width t) (lateTable (ready t)) (Top.rules (ready t).rates) :=
  Bounds.plan t (compareRate t) (Top.rules t.rates)

namespace Core

variable (S : Core t hd k) (h : Bounds t e (lateTable t) (Top.rules t.rates))
    (A : Active t e hd k)

def top [method : GI.Vector.Affine.Job.Seed.Policy d] : ConfinedEquations hd k (Top.rules t.rates) :=
  fun _ he => ⟨Top.equations he S.tables S.correct S.priced S.models,
    Top.confined he S.tables S.correct S.priced S.models⟩

def dispatch : Dispatch S e (lateTable t) :=
  fun R he hm => {
    toAddresses := A.atRoot R he hm
    compare := supplier S h.paths (h.late _) }

open scoped GI.Vector.Affine.Job.Seed.DirectTables

def solver : Ordinary.Exact.Solver (t.rules.aggregate.withLinear t.rates.operation) d :=
  Enumeration.solver S h (Core.top S) (Core.dispatch S h A)

theorem solver_correct : (Core.solver S h A).Correct :=
  Enumeration.solver_correct S h (Core.top S) (Core.dispatch S h A)

theorem solver_priced : GI.Enumeration.Exact.Priced (Core.solver S h A) :=
  Enumeration.solver_priced S h (Core.top S) (Core.dispatch S h A)

end Core

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration.Model

open GI.Bound GI.Simple GI.Height GI.Tables

export GI.Faithful.Ordinary.Frame.Quartic.Model (exponent short cost cost_bound affineExponent seed width affineExponent_ge)

variable {d : ℕ} (base : Raised.Plan) (k : ℕ)
    (main : GI.CFSG.Factors) (hd : 5 ≤ d) {β : ℕ} [GI.Enumeration.Cells β]

def plan := ready (seed base k)


theorem bounds :
    Bounds (plan base k) (width base k) (lateTable (plan base k))
      (Top.rules (plan base k).rates) :=
  ready_bounds (seed base k)

/-- At index zero a two-point orbit search suffices. All larger indices
retain the general algorithm and the same uniform upper bound. -/
def core : Core (plan base k) hd k where
  order := main.aut.order
  models := main
  estimates := main.outer_estimates
  tables := Matching.tables base.rates hd main.aut
  correct := Matching.tables_correct base.rates hd main.aut
  priced := Matching.tables_priced base.rates hd main.aut
  affine := Inflated.Two.select (GI.Vector.Affine.procedures short main.aut (GI.Vector.Affine.selector d k)
    (GI.Vector.Affine.principal short main.aut k)).solver
  bounded := Inflated.Two.select_priced (affineExponent_ge k) <|
    GI.Vector.Affine.affine_priced short main.aut _ cost_bound
    (GI.Vector.Affine.principal_priced short main.aut k cost_bound)

def rules := (plan base k).rules.aggregate.withLinear (plan base k).rates.operation

variable (A : Active (plan base k) (width base k) hd k)

def solver : Ordinary.Exact.Solver (rules base k) d :=
  Core.solver (core base k main hd) (bounds base k) A

theorem solver_correct : (solver base k main hd A).Correct :=
  Core.solver_correct (core base k main hd) (bounds base k) A

theorem solver_priced : GI.Enumeration.Exact.Priced (solver base k main hd A) :=
  Core.solver_priced (core base k main hd) (bounds base k) A

end GI.Faithful.Ordinary.Frame.Enumeration.Model
