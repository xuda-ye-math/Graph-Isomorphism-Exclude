module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Adapt

@[expose] public section

/-!
# Changing the numbering without changing the ordered coset

A table conversion is reused at every entry in a generator list.
For an absent answer the branch writes the original negative flag.
The branch for a successful answer copies the positive flag and
converts the coset contents, preserving every repetition.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Formula.Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {n m : α → ℕ}
    {u : ∀ i, G i →* Perm (n i)} {v : ∀ i, G i →* Perm (m i)}

structure Convert (Γ : Formula.Context α)
    (u : ∀ i, G i →* Perm (n i)) (v : ∀ i, G i →* Perm (m i)) : Prop where
  degree : Num Γ n
  atPoint : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ j z, Δ.val (r j) z = Γ.val j (e z)) → ∀ g : ∀ z, G (e z),
    Scan.Table Δ (fun z => u (e z) (g z)) → Scan.Table Δ (fun z => v (e z) (g z))

namespace Convert

variable (h : Convert Γ u v)
include h

theorem table (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => v i (g i)) :=
  h.atPoint id id (fun _ _ => rfl) g hg

theorem list (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (u i))) :
    PermList Γ (fun i => (l i).map (v i)) := by
  apply Atom.Probe.mapTables (l := l) (fun i => v i)
    (Atom.Probe.count (l := l) (f := fun i => u i) hl)
  exact h.atPoint (Δ := Γ.bindFin (fun i => (l i).length)) Sigma.fst some (fun _ _ => rfl) (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => u i) hl h.degree)

theorem coset (c : ∀ i, GeneratorCoset (G i))
    (hc : Word Γ (fun i => Pullback.coset (u i) (c i))) :
    Word Γ (fun i => Pullback.coset (v i) (c i)) := by
  obtain ⟨hs,hr⟩ := Pullback.parts u c h.degree hc
  exact Word.append (h.list (fun i => (c i).generators) hs) (h.table (fun i => (c i).rep) hr)

theorem reply (c : ∀ i, Option (GeneratorCoset (G i)))
    (hc : Word Γ (fun i => Pullback.reply (u i) (c i))) :
    Word Γ (fun i => Pullback.reply (v i) (c i)) := by
  have ht := h.coset (fun i => (c i).getD ⟨[],1⟩) (Pullback.content u c h.degree hc)
  apply (hc.iteTop ((Word.bit _ true).append ht) (Word.bit _ false)).congr
  intro i
  cases c i <;> rfl

theorem comp (f : ∀ i, H i →* G i) :
    Convert Γ (fun i => (u i).comp (f i)) (fun i => (v i).comp (f i)) :=
  ⟨h.degree,fun e r he g hg => h.atPoint e r he (fun z => f (e z) (g z)) hg⟩

end Convert
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

