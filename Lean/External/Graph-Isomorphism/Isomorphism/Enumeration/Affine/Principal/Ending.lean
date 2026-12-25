module

public import Isomorphism.Quartic.Affine.Principal.Ending
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Ordered completion of a principal chain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.Tables GI.Faithful.Inflated

namespace Ending

variable {a i : ℕ} (T : Ending a i)

def EnumerationRuns := Routine (fun z : Final a i => z.d) (fun z => z.enumerationCap) Final.input T.output

end Ending
end GI.RAM.First.Quartic.Inflation.Affine.Principal
