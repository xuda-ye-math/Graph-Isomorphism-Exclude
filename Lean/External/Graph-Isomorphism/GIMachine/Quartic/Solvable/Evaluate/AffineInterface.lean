module

public import GIMachine.First.Quartic.Projection.Inflation.Affine.Data

@[expose] public section

/-!
# Evaluation on a faithful numbering of an affine problem

The numbering can differ from the original point order of the frame.
The two results use exactly the probes and spanning rows of that frame.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Vector.Affine

def Evaluates : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)},
    Data Γ u x → (∀ a, Function.Injective (u a)) →
    ∀ g : ∀ a, (M a).G, Scan.Table Γ (fun a => u a (g a)) →
      Word Γ (fun a => imageWord (M a) (g a)) ∧
      Word Γ (fun a => row (M a).coords ((x a).f (g a)))

end GI.RAM.First.Quartic.Inflation.Affine
