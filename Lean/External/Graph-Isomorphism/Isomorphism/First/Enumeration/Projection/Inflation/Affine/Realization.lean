module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Realization
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Advance.Result
public import Isomorphism.Enumeration.Affine.Digit.Provider
public import Isomorphism.Enumeration.Affine.Induced.Result
public import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
public import Isomorphism.Enumeration.Affine.Principal.Ending
public import Isomorphism.Enumeration.Affine.Principal.Result
public import Isomorphism.Enumeration.Affine.Seed.Result
public import Isomorphism.Enumeration.Affine.Short.Provider
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy

@[expose] public section

/-!
# Execution of the ordered affine algorithms
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine)

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem nonlinear_realized_enumeration : (nonlinear main i).backend.enumerationRoutine :=
  Seed.enumerationConcrete main (automorphism main) i

theorem ending_realized_enumeration (solve : Solvable.Solver) : (ending i).EnumerationRuns :=
  Induced.ending_runs_enumeration Letters.images Letters.visible engine
    (Descent.enumerationIntersections i (Price.domainPower autPower i)) (Digit.enumerationRuns i solve)

theorem linear_realized_enumeration (solve : Solvable.Solver) : EnumerationLinearRoutine (linear main i) :=
  Principal.Ending.enumerationRuns (automorphism main) (ending i)
    (Principal.enumerationAdvances i (automorphism main)) Principal.assembles (ending_realized_enumeration i solve)

end GI.RAM.QuarticProjection.Inflation.Affine
