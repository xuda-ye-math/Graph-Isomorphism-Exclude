module

public import Isomorphism.Quartic.Affine.Digit.Interface
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Input and output of the residual digit solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Faithful GI.RAM.Quartic

def EnumerationRuns (i : ℕ) (E : GI.Vector.Affine.Short.Engine) :=
  Descent.Routine (fun z : Case i => z.d) (fun z => z.enumerationCap)
    Case.argument (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Digit
