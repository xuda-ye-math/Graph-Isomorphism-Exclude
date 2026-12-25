module

public import Isomorphism.Quartic.Affine.Induced.Interface
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A single short-domain constraint on an arbitrary affine cover
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.Faithful GI.Vector.Affine GI.SingleExponential.Inflation

def SingleExponentialPulls (i b : ℕ) (E : Short.Engine) :=
  Descent.Routine (fun z : Pull b => z.d) (fun z => capacity z.d i z.N)
    Pull.input (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
