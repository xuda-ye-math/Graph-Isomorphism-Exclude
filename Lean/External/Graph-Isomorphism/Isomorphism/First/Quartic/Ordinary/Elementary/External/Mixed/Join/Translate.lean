module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Intersect
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Run
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Translating an optional retained coset back into the parent action

No representative is recorded for an empty reply. For a successful
answer the representative is right translated, while the generator
list is included without any multiplication.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {α : Type} {Γ : Formula.Context α}

theorem shiftedWord {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (f : ∀ i, G i →* H i) (u : ∀ i, H i →* Perm (n i))
    (b : ∀ i, H i) (p : ∀ i, GeneratorCoset (G i)) (w : Num Γ n)
    (h : Word Γ (fun i => Pullback.coset ((u i).comp (f i)) (p i)))
    (base : Scan.Table Γ (fun i => u i (b i))) :
    Word Γ (fun i => Pullback.coset (u i) (shifted (f i) (b i) (p i))) := by
  obtain ⟨s,r⟩ := Pullback.parts (fun i => (u i).comp (f i)) p w h
  apply (Word.append s (r.mul base w)).congr
  intro i
  change _ = ((Codec.permutation _).list.put (((p i).generators.map (f i)).map (u i)) ++
    (Codec.permutation _).put (u i (f i (p i).rep * b i)))
  rw [map_mul,List.map_map]
  rfl

theorem placedWord {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (f : ∀ i, G i →* H i) (u : ∀ i, H i →* Perm (n i))
    (b : ∀ i, H i) (p : ∀ i, Option (GeneratorCoset (G i))) (w : Num Γ n)
    (h : Word Γ (fun i => Pullback.reply ((u i).comp (f i)) (p i)))
    (base : Scan.Table Γ (fun i => u i (b i))) :
    Archive.Visible Γ (fun i => Pullback.coset (u i)) (fun i => placed (f i) (b i) (p i)) := by
  let q := fun i => (p i).getD ⟨[],1⟩
  have one := shiftedWord f u b q w
    (Pullback.content (fun i => (u i).comp (f i)) p w h) base
  have row := Archive.single (f := @id Bits)
    (x := fun i => Pullback.coset (u i) (shifted (f i) (b i) (q i))) one
  apply (h.iteTop row (Archive.none _ (@id Bits))).congr
  intro i
  dsimp only [q]
  cases (p i) <;> rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
