module

public import GIMachine.Quartic.Affine.Nonunit.Visible
public import GIReduce.Algebra.Finite.Nonunit.Twisted

@[expose] public section

/-!
# Interface for the self-centralizing field branch

Both bases are the exact ordered bases used by the algebra algorithm.
The linear embedding is supplied by its columns on the field basis.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

abbrev Twist : Prop :=
  ∀ {α : Type} {Γ : Context α} {p n e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L B : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    [∀ a, Ring (B a)] [∀ a, Algebra (ZMod (p a)) (B a)]
    [∀ a, Finite (L a)] [∀ a, Nontrivial (B a)] [∀ a, DecidableEq (L a)]
    [∀ a, Finite (B a)]
    (φ : ∀ a, L a →ₐ[ZMod (p a)] B a)
    (b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (B a))
    (c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)),
    Visible Γ b → Visible Γ c →
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (c a)).gens.map (φ a))) →
    ∀ (hm : ∀ a, GI.FiniteAlgebra.Nonunit.Maximal (φ a))
      (ht : ∀ a, ¬Function.Surjective (φ a)),
      Word Γ (fun a => row (Coordinates.fromBasis (b a)).tests
        (GI.FiniteAlgebra.Nonunit.twisted (φ a) (Coordinates.fromBasis (b a))
          (c a) (hm a) (ht a)).val)

end GI.RAM.Quartic.Nonunit
