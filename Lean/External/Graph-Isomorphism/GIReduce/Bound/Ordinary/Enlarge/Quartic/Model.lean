module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import GITheory.FPT.Height
public import GIReduce.Bound.Ordinary.Elementary.Two
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Install
public import GITheory.Group.Height.Outer.Geck.Diagram.Final
public import GIReduce.Bound.Window.Bridge
public import GIReduce.Table.Fixed.Prefix.Matching
public import GIReduce.Vector.Affine.Cuts.Charge
public import GIReduce.Vector.Affine.Induced.Power

@[expose] public section

/-!
# A uniform structural solver from the two active algorithms

The simple models give the exceptional order and the height estimate.
The table reduction and the bounded affine algorithm have uniform
rates, independent of the degree parameter. The choice of an exponent
for the short intersection algorithm leaves its program fixed.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Model

open GI.Bound GI.Simple GI.Height GI.Tables

def exponent : ℕ := max 17408 ((2 * GI.CFSG.rootExponent)^2)

def short : GI.Vector.Affine.Short.Engine := ⟨Window.Bridge.algorithm,Window.Bridge.correct⟩

def cost := Classical.choose Window.Bridge.priced

theorem cost_bound : Window.Bridge.algorithm.Priced cost :=
  Classical.choose_spec Window.Bridge.priced

def affineExponent (k : ℕ) :=
  7 + max 40 (GI.Vector.Affine.leafPower exponent k cost
    (GI.Vector.Affine.principalExponent exponent k cost))

variable {d : ℕ} (base : Raised.Plan) (k : ℕ)
    (main : GI.CFSG.Factors) (hd : 5 ≤ d)

/-- The operation prices and any additional reserve are supplied by
the application. The domain and depth are fixed by the mixed path. -/
def seed : Raised.Plan :=
  {base with
    a := exponent
    b := affineExponent k
    rates := Matching.rates base.rates exponent}

def plan := ready (seed base k)

def width := Coverage.width (seed base k)

theorem bounds :
    Bounds (plan base k) (width base k) (lateTable (plan base k))
      (Top.rules (plan base k).rates) :=
  ready_bounds (seed base k)

theorem affineExponent_ge (k : ℕ) : 8 ≤ affineExponent k :=
  (by decide : 8 ≤ 7 + 40).trans (Nat.add_le_add_left (le_max_left _ _) _)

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
  (core base k main hd).solver (bounds base k) A

theorem solver_correct : (solver base k main hd A).Correct :=
  (core base k main hd).solver_correct (bounds base k) A

theorem solver_priced : GI.Quartic.Exact.Priced (solver base k main hd A) :=
  (core base k main hd).solver_priced (bounds base k) A

end GI.Faithful.Ordinary.Frame.Quartic.Model
