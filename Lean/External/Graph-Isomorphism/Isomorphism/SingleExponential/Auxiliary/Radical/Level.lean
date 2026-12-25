module

public import Isomorphism.SingleExponential.Auxiliary.Radical.Powers
public import Isomorphism.SingleExponential.Auxiliary.Layers.Quotient
public import GIReduce.Auxiliary.Radical.Obstruction

@[expose] public section

/-!
# Bases and the semisimplicity test for a matched layer

The matched ring has its own ordered basis of pairs. Its projection
to the first quotient uses the same residue basis at every layer.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev pairBasis := (k.stage r j).pairs k.d (k.current r) (k.firstBasis r) (k.secondBasis r)
abbrev baseBasis := (k.stage r j).coefficients k.d (k.current r) (k.pairBasis r j).2
abbrev upperBasis := (k.stage r j).upper k.d (k.current r)
abbrev layerBasis := (k.stage r j).vector k.d (k.current r) (k.pairBasis r j).2

abbrev ObstacleRows := Obstruction.IdealRows (k.stage r j).base (k.residueBasis r).1

def obstruction : Obstruction.Result (k.stage r j).base (k.residueBasis r).1 := by
  let _ := k.residueFinite r
  let _ := k.residueSimple r
  exact Obstruction.test k.d (k.residueBasis r).2 (k.baseBasis r j).2

def obstructed : Prop := ∃ o, k.obstruction r j = .bad o

end Equation

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
