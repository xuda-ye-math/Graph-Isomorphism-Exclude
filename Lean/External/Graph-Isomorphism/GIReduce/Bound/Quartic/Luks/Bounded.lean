module

/-
Adapted from troyjlee/graph-iso-lean, commit
70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a, GraphIso/Luks/Strategy.lean.
This version restricts the primitive order premise to degrees at most n.
SPDX-License-Identifier: Apache-2.0
See External/graph-iso-lean/LICENSE for the full license.
-/
public import Mathlib.GroupTheory.GroupAction.Primitive

@[expose] public section

/-!
# Primitive sections up to the permutation degree

The order estimate used by Luks's recursion is needed only on the
blocks of an invariant window. Their number is at most the input degree.
-/

namespace GI.Quartic.Luks

/-- Every primitive action of a subgroup on between two and `n` points
has image order at most the degree of that action raised to `c`. -/
def PrimBounded {n : ℕ} (G₀ : Subgroup (Equiv.Perm (Fin n))) (c : ℕ) : Prop :=
  ∀ H : Subgroup (Equiv.Perm (Fin n)), H ≤ G₀ →
    ∀ (k : ℕ) (φ : H →* Equiv.Perm (Fin k)), 2 ≤ k → k ≤ n →
      MulAction.IsPreprimitive φ.range (Fin k) → Nat.card φ.range ≤ k ^ c

end GI.Quartic.Luks
