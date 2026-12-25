module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Prefix

@[expose] public section

/-!
# Ordered vector execution without an extra size premise

Inspect the final cursor. A missing answer is reported by replaying
the interrupted component. If no answer is missing, tabulate the
individual outputs using fresh scans of the same original tape.
This also emits the correct zero header for an empty vector.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {l : ∀ i, Fin (n i) → Script} {a : ∀ i, Fin (n i) → Bits}
    {b : α → Bool} {w v : α → Bits}

namespace Batch

def packed {m : ℕ} (f : Fin m → Bits) := Codec.nat.put m ++ (List.finRange m).flatMap f

variable (hn : Num Γ n) (cell : Cells Γ l a)
    (visit : ∀ i, Served ((List.finRange (n i)).flatMap (l i)) (w i) (b i) (v i))
    (tape : Word Γ w)

include hn cell visit tape

theorem completed_vector (hb : ∀ i, b i = true) :
    Word Γ (fun i => packed (a i)) := by
  have sub := cell.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
  have item := completed_cell (l := fun z => l z.1) (a := fun z => a z.1)
    (b := fun z => b z.1) (v := fun z => v z.1) (hn.liftFin n) sub
    (fun z => visit z.1) (tape.liftFin n) (fun z => hb z.1) Sigma.snd (Num.finIndex Γ n)
  apply (hn.put.append (Word.tabulateFin hn (f := a) item)).congr
  intro i
  rw [packed,List.flatMap_def,List.ofFn_eq_map]

theorem full (h : ∀ i, (sweep (visit i) (n i)).pos = n i) :
    Word Γ (fun i => report (packed (a i)) (b i) (v i)) := by
  let x := fun i => sweep (visit i) (n i)
  have hb := fun i => ((x i).exhausted (h i)).1
  have out := completed_vector hn cell visit tape hb
  have tail := (parse x (prefix_word hn cell visit tape hn)).2
  apply ((Word.bit Γ false).append ((Fields.frame_word out).append tail)).congr
  intro i
  rw [((x i).exhausted (h i)).2,hb i]
  rfl

theorem blocked (h : ∀ i, (sweep (visit i) (n i)).pos ≠ n i) :
    Word Γ (fun i => report (packed (a i)) (b i) (v i)) := by
  let x := fun i => sweep (visit i) (n i)
  have g := fun i => lt_of_le_of_ne (x i).within (h i)
  let z := fun i => (⟨(x i).pos,g i⟩ : Fin (n i))
  obtain ⟨hp,hr⟩ := parse x (prefix_word hn cell visit tape hn)
  have step := cell id id (fun _ _ => rfl) z hp
  have pause : Word Γ (fun i => true :: v i) :=
    step id (fun i => (missing (visit i) (g i)).2) hr
  apply pause.congr
  intro i
  rw [(missing (visit i) (g i)).1]
  rfl

theorem run : Word Γ (fun i => report (packed (a i)) (b i) (v i)) := by
  let x := fun i => sweep (visit i) (n i)
  have hp := (parse x (prefix_word hn cell visit tape hn)).1
  apply cases_word (First.Quartic.LabelScheme.bit_eq_num hp hn)
  · let f := @Subtype.val α (fun i => (x i).pos = n i)
    have sub := cell.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)
    exact full (l := fun i => l (f i)) (a := fun i => a (f i)) (b := b ∘ f) (v := v ∘ f)
      (hn.reindex f) sub (fun i => visit (f i)) (tape.reindex f) (fun i => i.property)
  let f := @Subtype.val α (fun i => (x i).pos ≠ n i)
  have sub := cell.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)
  exact blocked (l := fun i => l (f i)) (a := fun i => a (f i)) (b := b ∘ f) (v := v ∘ f)
    (hn.reindex f) sub (fun i => visit (f i)) (tape.reindex f) (fun i => i.property)

end Batch

theorem Plays.vector (hn : Num Γ n) (cell : Batch.Cells Γ l a) :
    Plays Γ (fun i => (List.finRange (n i)).flatMap (l i))
      (fun i => Codec.nat.put (n i) ++ (List.finRange (n i)).flatMap (a i)) := by
  intro β f w v b visit tape
  have sub := cell.pull (Δ := Γ.reindex f) f id (fun _ _ => rfl)
  exact Batch.run (l := fun i => l (f i)) (a := fun i => a (f i)) (b := b) (v := v)
    (hn.reindex f) sub visit tape

end GI.Quartic.OrdinaryRAM.Regular.Layers

