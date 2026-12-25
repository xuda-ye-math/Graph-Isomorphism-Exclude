module

public import GIMachine.Quartic.Affine.Polynomial.Correct
public import GIMachine.Quartic.Affine.Polynomial.Iteration

@[expose] public section

/-!
# Quotient and remainder of visible polynomials

The two words are projections of the same division loop. All input
pairs are admitted, including a zero dividend or a zero divisor.
-/

namespace GI.RAM.Quartic.Factor.Written

noncomputable section

open Module Polynomial GI.FiniteAlgebra Formula Elimination Nonunit

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)}
    {f g : ∀ a, (L a)[X]}

theorem divMod (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Word Γ (fun a => Division.wire (b a) (f a / g a,f a % g a)) :=
  (Division.iterate hf hg v).congr fun a =>
    congrArg (Division.wire (b a)) (Division.result (f a) (g a))

theorem div (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => f a / g a) :=
  (Division.read (fun a => (f a / g a,f a % g a)) (hf.divMod hg v)).1

theorem mod (hf : Written Γ b f) (hg : Written Γ b g) (v : Visible Γ b) :
    Written Γ b (fun a => f a % g a) :=
  (Division.read (fun a => (f a / g a,f a % g a)) (hf.divMod hg v)).2

end

end GI.RAM.Quartic.Factor.Written
