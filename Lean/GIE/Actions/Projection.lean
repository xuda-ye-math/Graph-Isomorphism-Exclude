module

public import GIE.Actions.Action

@[expose] public section

/-! # Forgetting one factor while preserving the entire image -/

noncomputable section
namespace GIE.Actions

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]

theorem left_word (a : ∀ i, G i →* Maps (n i)) (c : ∀ i, H i →* Maps (m i))
    (z : ∀ i, Option (GeneratorCoset (G i × H i))) (hn : Num Γ n) (hm : Num Γ m)
    (w : Word Γ (fun i => Solvable.reply (block (a i) (c i)) (z i))) :
    Word Γ (fun i => Solvable.reply ((a i).comp (MonoidHom.fst _ _)) (z i)) := by
  let u i := block (a i) (c i)
  let l i := Solvable.generators (z i)
  let v i := (l i).length
  let p i := Solvable.representative (z i)
  obtain ⟨hl,hp⟩ := Solvable.parts u z (hn.add hm) w
  apply Solvable.assemble _ _ (Solvable.absent u z w)
  · apply Atom.Probe.mapTables (l := l) _ (hl.count.congr fun _ => List.length_map _)
    let x := fun r : Pos v => (l r.1).get r.2
    exact extract (g := fun r => a r.1 (x r).1) (h := fun r => c r.1 (x r).2)
      (hn.liftFin v) (mapped_entry l (fun i => u i) hl (hn.add hm))
  · exact extract (g := fun i => a i (p i).1) (h := fun i => c i (p i).2) hn hp

theorem image_word (a : ∀ i, G i →* Maps (n i)) (f : ∀ i, H i →* G i)
    (z : ∀ i, Option (GeneratorCoset (H i)))
    (w : Word Γ (fun i => Solvable.reply ((a i).comp (f i)) (z i))) :
    Word Γ (fun i => Solvable.reply (a i) ((z i).map (GeneratorCoset.project (f i)))) := by
  apply w.congr
  intro i
  cases z i <;> simp [Solvable.reply,GeneratorCoset.project,List.map_map,Function.comp_def]

end GIE.Actions
