module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Marks
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Block

@[expose] public section

/-!
# Numbered tables of the retained ambient subgroup

Transport is reversible on the image of the stated inclusion,
which extends an element by the identity. No inverse of the
projection of the actual cut kernel is assumed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

variable {α β : Type} {Γ : Formula.Context α} {G X L P : α → Type} {ι : α → Type v}
    [∀ i, Group (G i)] [∀ i, Group (L i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, DecidableEq (ι i)] {k b : α → ℕ}
    {A : ∀ i, GI.Position.Batches.Mixed.Layout (G i) (X i) (ι i)}
    {η : ∀ i, L i →* (A i).ambient}
    {R : ∀ i, Presentation (A i) (η i) (P i) (k i)}
    {v : ∀ i, P i ≃ Fin (b i)}

open WreathAction

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (G i)]
    [∀ i, Finite (L i)] (h : Exposed Γ R v)
    (p : ∀ i, Tables.Roster ((subsets (A i).action).comap (η i))) (j : ∀ i, (p i).Index)
    (bits : Word Γ (fun i => Child.retained (R i) (p i) (j i)))

namespace Exposed

include h bits

variable (g : ∀ i, ((A i).shrink ((p i).atRow (j i))).ambient)

theorem down (hg : Scan.Table Γ (fun i => ambient (R i) (v i)
    ((A i).included ((p i).atRow (j i)) (g i)))) :
    Scan.Table Γ (fun i => ambient ((R i).child (p i) (j i)) (v i) (g i)) := by
  simp only [Child.ambient_eq]
  exact (h.slots p j bits).down h.width hg
    (fun i => Child.commutes (R i) (p i) (j i) (g i))

theorem up (hg : Scan.Table Γ (fun i => ambient ((R i).child (p i) (j i)) (v i) (g i))) :
    Scan.Table Γ (fun i => ambient (R i) (v i)
      ((A i).included ((p i).atRow (j i)) (g i))) := by
  simp only [Child.ambient_eq] at hg
  exact (h.slots p j bits).up h.width hg
    (fun i => Child.commutes (R i) (p i) (j i) (g i))
    (fun i => Child.fixed (R i) (p i) (j i) (g i))

end Exposed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

