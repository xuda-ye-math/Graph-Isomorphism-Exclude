module

public import GIMachine.Quartic.Affine.Merged.Interface
public import GIReduce.Vector.Affine.Principal.Quartic.Images

@[expose] public section

/-!
# The local image formula and its resource bound

The exact output of the chosen solver is exposed to the lift. The
enumerating implementation receives enough room to scan all letter
permutations, which is affordable under the quartic degree estimate.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.Vector.Affine.Frame (Images)

def VisibleAt (A : Images) (bound : ℕ → ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ},
    Data Γ u x → (∀ a, Descent.View (M a) (u a)) →
    Principal.Covered Γ u C → ∀ (v w : ∀ a, (M a).V),
    Word Γ (fun a => Elimination.row (M a).coords.tests (v a)) →
    Word Γ (fun a => Elimination.row (M a).coords.tests (w a)) →
    Num Γ b → (∀ a, bound (C a).count ≤ b a) →
    Word Γ (fun a => Solvable.reply
      ((C a).letters.letterAction.toPerm.comp (C a).letters.combine)
      (A.run (C a) (v a) (w a)))

def Visible (A : Images) := VisibleAt A Nat.factorial

end GI.RAM.First.Quartic.Inflation.Affine.Merged
