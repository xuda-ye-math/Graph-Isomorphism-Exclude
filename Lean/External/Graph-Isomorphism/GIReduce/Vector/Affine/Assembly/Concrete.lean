module

public import GIReduce.Vector.Affine.Assembly.Intersection
public import GIReduce.Bound.Window.Bridge

@[expose] public section

/-!
# A verified unrestricted string service for the affine reduction

This file isolates the external string implementation from the
algebraic development. Its exponent is absolute.
-/

namespace GI.Vector.Affine.Short

open GI.Faithful.Window

def concrete : Engine := ⟨Bridge.algorithm,Bridge.correct⟩

theorem concrete_priced : ∃ c, concrete.algorithm.Priced c := Bridge.priced

end GI.Vector.Affine.Short
