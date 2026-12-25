module

public import Isomorphism.First.Enumeration.Projection.Chosen
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Concrete
public import Isomorphism.First.Enumeration.Projection.Inflation.Chief.Program
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Program
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Solvable
public import Isomorphism.First.Enumeration.Projection.Inflation.Listed.Program
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Program
public import Isomorphism.First.Quartic.Projection.Build
public import Isomorphism.First.Quartic.Projection.Cyclic.Program
public import Isomorphism.First.Quartic.Projection.Listed.Program
public import Isomorphism.First.Quartic.Projection.Plain
public import Isomorphism.First.Quartic.Projection.Program
public import Isomorphism.First.Quartic.Projection.Wide.Realize

@[expose] public section

/-!
# One projection program for the installed affine and diagonal procedures

The inner routine handles each layer in the computed normal chain.
The outer routine performs the cyclic, exhaustive and quick tests.
Each program is chosen before the degree or the input is supplied.
-/

noncomputable section

namespace GI.Enumeration.Exact

open GI.Faithful.Ordinary (Rules)
open GI.RAM.QuarticProjection
open GI.RAM.QuarticProjection.Inflation
open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.Quartic.Large (TopProgram)

variable (main : GI.CFSG.Factors) (k : ℕ) (c : Rules) (e : ℕ)

def ordinaryProgram : OrdinaryResidual k (fun d hd => chosen main d c.index e hd) :=
  enumerationProgram
    (Marked.enumerationProgram (k+2) c.index).some
    (Linear.enumerationBasic (Linear.enumerationSolvable (k+4) c.index solver))
    (Linear.enumerationVector (Affine.enumerationConcrete main c.index (k+4)))
    (Chief.Recovered.program main (k+2) c.index e)

def layerProgram : Layers k (projections main c e) :=
  let R := ordinary Listed.listing e (ordinaryProgram main (k+1) c e)
  let W := Wide.program (fun d hd => chosen_correct main d c.index e hd) R
  GI.RAM.QuarticProjection.layers (c := c) Listed.listing e
    (Wide.unlisted (GI.RAM.QuarticProjection.Cyclic.program k e) W)

def topProgram : TopProgram k (projections main c e) := top (layerProgram main k c e)

end GI.Enumeration.Exact
