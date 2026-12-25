module

public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import GIReduce.Bound.Quartic.Inflation.Projection
public import GIReduce.Bound.Window.Bridge
public import GIReduce.Vector.Affine.Cuts.Charge
public import GIReduce.Vector.Affine.Induced.Power
public import GITheory.Group.Classification.Explicit

@[expose] public section

/-!
# Closing the affine branch by the existing bounded-dimension algorithm

The affine branch uses the principal irreducible solver and the
checked binary string procedure. The classification input enters only
through its automorphism estimate. The chosen price exponent belongs to
the proof of the bound and does not select a string algorithm.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Vector.Affine

def engine : Short.Engine :=
  ⟨GI.Faithful.Window.Bridge.algorithm, GI.Faithful.Window.Bridge.correct⟩

noncomputable def stringPower := Classical.choose GI.Faithful.Window.Bridge.priced

theorem engine_priced : engine.algorithm.Priced stringPower :=
  Classical.choose_spec GI.Faithful.Window.Bridge.priced

noncomputable def affinePower (k : ℕ) :=
  let a := max 17408 ((2 * GI.CFSG.rootExponent)^2)
  7 + max 40 (leafPower a k stringPower (principalExponent a k stringPower))

noncomputable def affine (main : GI.CFSG.Factors) (d k : ℕ) :
    Inflated.AffineSolver d k :=
  (procedures engine main.aut (selector d k) (principal engine main.aut k)).solver

theorem affine_priced (main : GI.CFSG.Factors) (d k : ℕ) :
    (affine main d k).Priced (affinePower k) :=
  GI.Vector.Affine.affine_priced engine main.aut _ engine_priced
    (principal_priced engine main.aut k engine_priced)

noncomputable def classifiedPrice (k e : ℕ) : GI.Bound.Monomial :=
  price k (affinePower k) e

noncomputable def classified (main : GI.CFSG.Factors) (d k e : ℕ) :
    OrdinaryProjection d k :=
  projection (affine main d k) (affine_priced main d k) e

theorem classified_correct (main : GI.CFSG.Factors) (d k e : ℕ) :
    (classified main d k e).Correct :=
  projection_correct _ (affine_priced main d k) e

theorem classified_priced (main : GI.CFSG.Factors) {d : ℕ} (hd : 5 ≤ d)
    (k e : ℕ) :
    OrdinaryPriced (classified main d k e) (classifiedPrice k e) :=
  projection_priced _ (affine_priced main d k) e hd

end GI.Quartic.Inflation
