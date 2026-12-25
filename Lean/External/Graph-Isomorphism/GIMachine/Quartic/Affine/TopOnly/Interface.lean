module

public import GIReduce.Bound.Ordinary.Elementary.Pull
public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# The top action of an affine equation

The affine packet is accompanied by the degree and top image of each
generator. The test examines the linear action on the kernel. The
return path uses the same ordered section as the quotient solver.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly

open Formula Image GI.Faithful GI.Vector.Affine

abbrev Tests : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (_h : Data Γ u x) (_v : ∀ a, Descent.View (M a) (u a))
    (f : ∀ a, (M a).G →* Perm (n a)) (_hn : Num Γ n)
    (_ht : PermList Γ (fun a => (M a).gens.map (f a))),
    Num Γ (fun a => bit (Kills (M a).action (f a).ker))

abbrev Pulls : Prop :=
  ∀ {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (_h : Data Γ u x) (_v : ∀ a, Descent.View (M a) (u a))
    (f : ∀ a, (M a).G →* Perm (n a)) (_hn : Num Γ n)
    (_ht : PermList Γ (fun a => (M a).gens.map (f a)))
    (t : ∀ a, (x a).Through (f a))
    (_hl : ∀ a z, (t a).lift z = ((M a).lifts (f a)).pick z.val)
    (r : ∀ a, (t a).frame.Raw)
    (_hr : Word Γ (fun a => Solvable.reply (f a).range.subtype (r a))),
    Word Γ (fun a => Solvable.reply (u a) ((t a).pull (r a)))

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly
