module

public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Pull
public import GIReduce.Bound.Ordinary.Elementary.Probe

@[expose] public section

/-!
# Interface for the two capped affine orbit tests

A completed probe carries the shortened reply. Only two simultaneous
overflows set the continuation bit.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Probe

open Formula GI.Faithful GI.Vector.Affine

def output {p d m c : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} (u : M.G →* Perm m) :
    x.Reply ⊕ PLift (x.WideOrbit c) → Bits
  | .inl a => false :: Solvable.reply u a.answer
  | .inr _ => [true]

abbrev Computes : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {c : α → ℕ},
    Data Γ u x → (∀ a, Descent.View (M a) (u a)) → Num Γ c →
    Word Γ (fun a => output (u a) ((x a).probe (c a)))

end GI.RAM.First.Quartic.Inflation.Affine.Probe
