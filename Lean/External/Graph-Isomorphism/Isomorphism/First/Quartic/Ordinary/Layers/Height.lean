module

public import GIMachine.Quartic.Affine.Height.Enumerate.Result
public import GIMachine.Quartic.Affine.Height.Controls.Result
public import Isomorphism.Quartic.Affine.Height.Rates.Result

@[expose] public section

/-!
# The three operations of the physical height computation

The enumeration, pricing tests and selection controls use the same
ordered model. They are fixed before any frame is supplied.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM.First.Quartic.Inflation.Affine.Height

theorem heightOperations : GI.RAM.First.Quartic.Inflation.Affine.Height.Operations := ⟨enumerates,rates,checks⟩

end GI.Quartic.OrdinaryRAM.Regular.Layers
