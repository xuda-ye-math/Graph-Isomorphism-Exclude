module

public import GIMachine.Quartic.Affine.Nonprincipal.Wire
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Uniform RAM computation of the first visible section

The packet alone suffices to evaluate the cocycle, find the first
visible section, and solve the translation case. The remaining case
exports the exact ordered seed used by the perfect-section solver.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hi : ∀ a, (M a).action.Simple) (hn : ∀ a, ¬ Principal (M a).action (x a).f)

include h v

theorem first :
    Word Γ (fun a => dispatch (u a) ((x a).first (hi a) (hn a)).out) :=
  first_word h v evaluates hi hn

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
