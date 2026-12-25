module

public import GIE.Backend.Explicit
public import Integration.LogSquared.Exports

@[expose] public section

/-! # The two uniform programs used through the GI implementation boundary -/

namespace GIE

open GI GI.LogSquared GI.LogSquared.Wide.Wire.LeafPlay

/-- Both services come from the same classification input. The slot exponent
is chosen once before the vector program is applied to any leaf. -/
theorem providers_of_cfsg (classification : GI.CFSG) :
    Explicit.Uniform ∧ ∀ k : ℕ, AllVectors k :=
  ⟨GI.log_squared_explicit_of_cfsg classification,
    GI.log_squared_all_vectors_of_cfsg classification⟩

end GIE
