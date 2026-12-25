module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Tails

@[expose] public section

/-!
# Adjoining kernel generators and multiplying the representative on the right

The same operation also implements the final return to the larger
group, with the prefix of kernel generators empty.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

variable {α : Type} {Γ : Formula.Context α}

theorem translate {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i)
    (s : ∀ i, List (G i)) (r : ∀ i, G i) (z : ∀ i, Option (GeneratorCoset (H i)))
    (hn : Num Γ n) (hs : PermList Γ (fun i => (s i).map (u i)))
    (hr : Scan.Table Γ (fun i => u i (r i)))
    (hz : Word Γ (fun i => Pullback.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Pullback.reply (u i) (bringBack (s i) (f i) (r i) (z i))) := by
  let v := fun i => (u i).comp (f i)
  let b := fun i => (z i).getD ⟨[],1⟩
  obtain ⟨g,t⟩ := Pullback.parts v b hn (Pullback.content v z hn hz)
  have gens : PermList Γ (fun i => (s i ++ (b i).generators.map (f i)).map (u i)) := by
    apply Word.congr (hs.append g)
    intro i
    dsimp only
    rw [List.map_append,List.map_map]
    rfl
  have rep := SelectionRAM.table_mul u (fun i => f i (b i).rep) r hn t hr
  apply (hz.iteTop ((Word.bit _ true).append (Word.append gens rep)) (Word.bit _ false)).congr
  intro i
  dsimp only [b]
  cases z i <;> rfl

theorem finalTail {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i)
    (r : ∀ i, G i) (z : ∀ i, Option (GeneratorCoset (H i)))
    (hn : Num Γ n) (hr : Scan.Table Γ (fun i => u i (r i)))
    (hz : Word Γ (fun i => Pullback.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Pullback.reply (u i) (finish (f i) (r i) (z i))) :=
  translate u f (fun _ => []) r z hn (PermList.empty n) hr hz

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

