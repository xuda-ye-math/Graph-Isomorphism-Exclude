module

public import GIMachine.Quartic.Affine.Nonunit.Visible
public import GIReduce.Algebra.Finite.Norm

@[expose] public section

/-!
# Interfaces for norm preimages

All field elements use the coordinates of the top field. A base-field
unit is already embedded when it enters the routine. Neither interface
requires a second choice of basis for the base field.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination Polynomial

/-- The order of candidates is the order of the specified factorization. -/
abbrev BinomialRoots : Prop :=
  ∀ {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)]
    [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (_ : Visible Γ b) {r : α → ℕ} (x : ∀ a, (L a)ˣ),
    Num Γ r → (∀ a, (r a).Prime) →
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests (x a : L a)) →
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      (rootCandidates (p a) (b a) (X ^ (r a) - C (x a : L a))))

/-- Only the two degrees are supplied in unary. The field sizes stay binary. -/
abbrev NormPreimage : Prop :=
  ∀ {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {K L : α → Type} [∀ a, Field (K a)] [∀ a, Field (L a)] [∀ a, Algebra (K a) (L a)]
    [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    (_ : Visible Γ b) {m i : α → ℕ} (v : ∀ a, (K a)ˣ),
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests
      ((includeUnits (K a) (L a) (v a)) : L a)) →
    Num Γ m → Num Γ i →
    Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests
      ((normPreimage (p a) (b a) (m a) (p a ^ i a - 1) (p a ^ e a - 1) (v a)) : L a))

end GI.RAM.Quartic.Nonunit
