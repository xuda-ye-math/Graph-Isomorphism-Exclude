module

public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Advance

@[expose] public section

/-!
# Recovering one output from the original tape

The sweep can be stopped at any supplied index. For a completed
vector run it therefore suffices to repeat a bounded prefix scan
for each index and to read the answer of that one component.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Batch

variable {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {l : ∀ i, Fin (n i) → Script} {a : ∀ i, Fin (n i) → Bits}
    {b : α → Bool} {w v : α → Bits}

variable (hn : Num Γ n) (cell : Cells Γ l a)
    (visit : ∀ i, Served ((List.finRange (n i)).flatMap (l i)) (w i) (b i) (v i))
    (tape : Word Γ w)

include hn cell visit tape

theorem prefix_word {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun i => (sweep (visit i) (k i)).encoded) := by
  let code := fun i j => (sweep (visit i) j).encoded
  have start : Word Γ (fun i => code i 0) := (Num.const _ 0).put.append tape
  refine Word.iterate (v := code) start hk ?_ ((hn.add (Num.const _ 1)).add tape.length) ?_
  · let p := @Prod.fst α ℕ
    let Δ := (Γ.reindex p).adjoin (fun z => code z.1 z.2)
    let x := fun z : α × ℕ => sweep (visit z.1) z.2
    have sub := cell.pull (Δ := Δ) p some (fun _ _ => rfl)
    exact advance (Γ := Δ) (n := n ∘ p) (l := fun z => l z.1) (a := fun z => a z.1)
      (b := b ∘ p) (v := v ∘ p) x (hn.pull p some (fun _ _ => rfl)) sub (Word.input Δ none)
  intro i j _
  dsimp only [code,Cursor.encoded]
  rw [List.length_append,Codec.nat_length]
  exact Nat.add_le_add (Nat.succ_le_succ (sweep (visit i) j).within) (bound (visit i) j)

theorem completed_cell (hb : ∀ i, b i = true)
    (z : ∀ i, Fin (n i)) (hz : Num Γ (fun i => (z i).val)) :
    Word Γ (fun i => a i (z i)) := by
  let x := fun i => sweep (visit i) (z i).val
  let tail := fun i => (sweep (visit i) ((z i).val+1)).rest
  have given := (parse x (prefix_word hn cell visit tape hz)).2
  have step := cell id id (fun _ _ => rfl) z hz
  have seen : Word Γ (fun i => false :: (Driver.frame (a i (z i)) ++ tail i)) :=
    step id (fun i => component (visit i) (hb i) (z i)) given
  have recv : Word Γ (fun i => Driver.frame (a i (z i)) ++ tail i) :=
    seen.drop (Num.const _ 1)
  exact (Fields.split recv).1

end Batch

end GI.Quartic.OrdinaryRAM.Regular.Layers

