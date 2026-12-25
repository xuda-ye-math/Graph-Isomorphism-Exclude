module

public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Choice
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Cost
public import Isomorphism.Quartic.Affine.Seed.Result
public import Isomorphism.Quartic.Affine.Principal.Result
public import Isomorphism.Quartic.Affine.Advance.Result
public import Isomorphism.Quartic.Affine.Induced.Result
public import Isomorphism.Quartic.Affine.Letters.Result
public import Isomorphism.Quartic.Affine.Short.Provider
public import Isomorphism.Quartic.Affine.Digit.Provider
public import GIMachine.Quartic.Affine.Advance.Finish

@[expose] public section

/-!
# Execution of the ordered affine algorithms

The nonprincipal routine uses the concrete direct construction. The
principal routine first computes the chain, then constructs the induced
short-domain comparison and finishes its remaining digit recursion.
In each branch the output word includes the chosen generator order.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine)

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem nonlinear_realized : (nonlinear main i).backend.routine :=
  Seed.concrete (automorphism main) i

theorem ending_realized (solve : Solvable.Solver) : (ending i).Runs :=
  Induced.ending_runs Letters.images Letters.visible engine
    (Descent.intersections i (Price.domainPower autPower i)) (Digit.runs i solve)

theorem linear_realized (solve : Solvable.Solver) : LinearRoutine (linear main i) :=
  Principal.Ending.runs (automorphism main) (ending i)
    (Principal.advances i (automorphism main)) Principal.assembles (ending_realized i solve)

end GI.RAM.QuarticProjection.Inflation.Affine
