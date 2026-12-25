module

public import GIMachine.Quartic.Affine.Advance.Code
public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIReduce.Vector.Affine.Principal.Branches

@[expose] public section

/-!
# The projective letter-image call

The image procedure works with a single source and a single target in
the operator space. Its budget is visible in unary. The ordered kernel
and all lifts back to the original group are computed outside this call.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

def ImageSolver : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ},
    Data Γ u x → (∀ a, Descent.View (M a) (u a)) →
    Principal.Covered Γ u C → ∀ (v w : ∀ a, (M a).V),
    Word Γ (fun a => Elimination.row (M a).coords.tests (v a)) →
    Word Γ (fun a => Elimination.row (M a).coords.tests (w a)) →
    Num Γ b → (∀ a, GI.Vector.Affine.Frame.LetterCover.cap (C a).count ≤ b a) →
    Word Γ (fun a => Solvable.reply
      ((C a).letters.letterAction.toPerm.comp (C a).letters.combine)
      ((C a).imageAnswer (v a) (w a)))

end GI.RAM.First.Quartic.Inflation.Affine.Merged
