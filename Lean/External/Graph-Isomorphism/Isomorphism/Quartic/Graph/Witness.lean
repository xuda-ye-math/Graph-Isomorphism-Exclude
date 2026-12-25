module

public import Isomorphism.Quartic.Graph.Blocks
public import Isomorphism.Quartic.Graph.Launch

@[expose] public section

/-!
# Quartic graph witness from the prepared traversal and large expansion

The radical launch is part of the same program for all input degrees.
The witness and the logarithmic-window bound use exactly its two input
blocks, the static register reserve and the fixed table rates.
-/

noncomputable section

namespace GI.Quartic.Table

open GI.Tables GI.Graph.Rooted

def preparedProgram (k : ℕ) (r : Rates) (traversal large : RAM.Block) :=
  blocksProgram k (PreparedBlock.program 40 r traversal) large

variable (r : Rates) {k : ℕ} (hk : 65 ≤ k) (X : PreparedBlock 40 k r)
    {p : Faithful.Parameters} {S : ∀ d, 5 ≤ d → Expansion p d}
    (E : Large.Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct) (priced : ∀ d hd, (S d hd).Priced)

theorem prepared_bound :
    let A := linked hk (primitive_correct r) (Fixed.Quartic.prices r) (reduction_metered r)
      X.adjusted (E.intersections e correct priced)
    let C := Graph.Controller.localCoefficient (coefficient (deg := 40) le_rfl) A.C A.b *
      2 ^ (A.a * 5 ^ 4)
    let b := Graph.Controller.publicExponent (exponent (deg := 40) le_rfl) A.b
    let code := preparedProgram k r X.code E.code
    0 < C ∧ (∀ n d, OnOrder code n d (QuarticBudget C A.a b n d)) ∧
      ∀ K n d : ℕ, d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)) →
        OnOrder code n d (C * (n + 2) ^ (2 * (A.a * K) + b)) :=
  blocks_bound hk (primitive_correct r) (Fixed.Quartic.prices r) (reduction_metered r)
    X.adjusted E e correct priced

include hk X E e correct priced in
theorem uniform_of_prepared : UniformQuarticGI :=
  uniform_of_blocks r hk X.adjusted E e correct priced

end GI.Quartic.Table
