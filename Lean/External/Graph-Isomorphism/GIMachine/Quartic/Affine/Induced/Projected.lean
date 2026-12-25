module

public import GIMachine.Quartic.Affine.Advance.Map
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.First.Meet.Formatter

@[expose] public section

/-!
# Sending an ordered coset through a visible homomorphism

The ambient action determines the original element uniquely.
Mapping a successful answer preserves every generator and its order,
even when the image on the short domain has a nontrivial kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {n : α → ℕ}

theorem projected (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (f : ∀ i, (M i).G →* Perm (n i)) (hn : Num Γ n)
    (hf : PermList Γ (fun i => (M i).gens.map (f i)))
    (q : ∀ i, Option (GeneratorCoset (M i).G))
    (hq : Word Γ (fun i => Solvable.reply (u i) (q i))) :
    Word Γ (fun i => Meet.tag ((q i).map (GeneratorCoset.project (f i)))) := by
  obtain ⟨hg,hr⟩ := Solvable.parts u q h.degree hq
  let l := fun i => Solvable.generators (q i)
  let b := fun i => (l i).length
  refine Solvable.assemble f q (Solvable.absent u q hq) ?_
    (Principal.mapAt h v f hn hf (fun i => Solvable.representative (q i)) hr)
  have ht := Atom.Probe.entries (l := l) (f := fun i => u i) hg h.degree
  exact Atom.Probe.mapTables (l := l) (fun i => f i)
    (Atom.Probe.count (l := l) (f := fun i => u i) hg)
    (Principal.mapAt (h.liftFin b) (fun z => v z.1) (fun z => f z.1)
      (hn.liftFin b) (hf.liftFin b) (fun z => (l z.1).get z.2) ht)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
