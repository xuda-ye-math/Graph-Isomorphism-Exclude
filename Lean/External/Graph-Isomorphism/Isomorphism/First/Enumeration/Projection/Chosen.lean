module

public import GIReduce.Bound.Enumeration.Inflation.Projection
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Choice
public import Isomorphism.First.Quartic.Projection.Service

@[expose] public section

/-!
# The projection installed in the faithful passes

The choice of ordered affine algorithms is shared by the mathematical
walk and its register program. Both use the same output generator list.
Only the order estimate for simple factors needs the classification premise.
-/

noncomputable section

namespace GI.Enumeration.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Descent (policy requestPower)
open GI.RAM.QuarticProjection.Inflation.Affine (linear nonlinear linearPower)
open GI.Quartic.Large (Projections)

def layers (k e : ℕ) : Monomial :=
  Cyclic.price e (Inflation.price k (requestPower (linearPower k)) e)

variable (main : GI.CFSG.Factors) (d k e : ℕ) (hd : 5 ≤ d)

def chosen : OrdinaryProjection d k :=
  Inflation.projection main hd (policy (linear main k) (nonlinear main k) d).solver
    (GI.RAM.QuarticProjection.Inflation.Affine.priced main k d) e

theorem chosen_correct : (chosen main d k e hd).Correct :=
  Inflation.projection_correct main hd _
    (GI.RAM.QuarticProjection.Inflation.Affine.priced main k d) e

theorem chosen_priced : OrdinaryPriced (chosen main d k e hd)
    (Inflation.price k (requestPower (linearPower k)) e) :=
  Inflation.projection_priced main hd _
    (GI.RAM.QuarticProjection.Inflation.Affine.priced main k d) e

def projection : Projection d k :=
  Cyclic.projection (chosen main d k e hd) (chosen_correct main d k e hd) e

theorem projection_correct : (projection main d k e hd).Correct :=
  Cyclic.correct _ (chosen_correct main d k e hd) _

theorem projection_priced : ProjectionPriced (projection main d k e hd) (layers k e) :=
  Cyclic.priced hd _ (chosen_correct main d k e hd) _ (chosen_priced main d k e hd)

def projections (c : Rules) (e : ℕ) : Projections c :=
  fun d hd => projection main d c.index e hd

end GI.Enumeration.Exact
