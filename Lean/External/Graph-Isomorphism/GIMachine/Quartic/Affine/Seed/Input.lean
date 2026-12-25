module

public import GIMachine.Quartic.Affine.Nonprincipal.View
public import GIReduce.Vector.Affine.Principal.Conjugation

@[expose] public section

/-!
# Visible data of one perfect section

The search for a factor and its permutation coordinates depends only
on the ordered cover, the two section lists and the chosen seed.
No matrix coefficients from the ambient module are required here.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}

structure Input (Γ : Context α) (u : ∀ a, (M a).G →* Perm (m a)) (x : ∀ a, Job (M a))
    (w : ∀ a, (x a).Seed) : Prop where
  view : ∀ a, Nonempty (Descent.View (M a) (u a))
  degree : Num Γ m
  perms : PermList Γ (fun a => (M a).gens.map (u a))
  lo : PermList Γ (fun a => (w a).lower.gens.map (u a))
  hi : PermList Γ (fun a => (w a).upper.gens.map (u a))
  seed : Scan.Table Γ (fun a => u a (w a).seed)

namespace Input

variable {Γ : Context α} {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {w : ∀ a, (x a).Seed} (h : Input Γ u x w)

include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Input Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z))
      (fun z => w (e z)) :=
  ⟨fun z => h.view (e z),h.degree.pull e r he,Word.pull h.perms e r he,
    Word.pull h.lo e r he,Word.pull h.hi e r he,Word.pull h.seed e r he⟩

theorem reindex {β : Type} (e : β → α) :
    Input (Γ.reindex e) (M := fun z => M (e z)) (fun z => u (e z))
      (fun z => x (e z)) (fun z => w (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (k : α → ℕ) :
    Input (Γ.bindFin k) (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1)
      (fun z => w z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem card : Num Γ (fun a => Fintype.card (P a)) :=
  h.degree.congr fun a => (h.view a).some.size.symm

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
