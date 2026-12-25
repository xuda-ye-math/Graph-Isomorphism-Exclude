module

public import Isomorphism.SingleExponential.Affine.Advance.Result
public import Isomorphism.SingleExponential.Affine.Digit.Provider
public import Isomorphism.SingleExponential.Affine.Induced.Result
public import Isomorphism.SingleExponential.Affine.Principal.Result
public import Isomorphism.SingleExponential.Affine.Short.Provider
public import Isomorphism.SingleExponential.Affine.Descent.Assemble
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Concrete

@[expose] public section

/-!
# Principal affine procedure from one image solver

The image solver works at the single-exponential letter bound.
The program explicitly runs the ordered normal chain, all induced
comparisons, and the scalar postprocessing.
-/

noncomputable section
namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine)
open GI.RAM.QuarticProjection.Inflation.Affine (autPower automorphism)

variable (main : GI.CFSG.Factors) (i : ℕ) (A : GI.Vector.Affine.Frame.Images)
    (visible : Merged.VisibleAt A (fun n => 2^n))

def ending : Principal.Ending autPower i :=
  Induced.ending A engine autPower i

def linear : ∀ d, LinearSolver d i :=
  (ending i A).solver (automorphism main)

include visible in
theorem ending_runs : (ending i A).SingleExponentialRuns :=
  Induced.ending_runs_singleExponential A visible engine
    (Descent.singleExponentialIntersections i (Price.domainPower autPower i))
    (Digit.singleExponentialRuns i Solvable.solver)

include visible in
theorem linear_runs : SingleExponentialLinearRoutine (linear main i A) :=
  Principal.Ending.singleExponentialRuns (automorphism main) (ending i A)
    (Principal.singleExponentialAdvances i (automorphism main)) Principal.assembles
    (ending_runs i A visible)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
