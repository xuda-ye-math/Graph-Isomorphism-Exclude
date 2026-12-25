module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Stages
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Iteration along a visible finite index

The counter is part of the actual work word. The update is inert
past the prescribed range, so its formula is total even when run
with a larger iteration index.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

theorem iterate (w : α → ℕ → Bits) {m B : α → ℕ}
    (count : Num Γ m) (bound : Num Γ B)
    (start : Word Γ (fun i => w i 0))
    (small : ∀ i k, (w i k).length ≤ B i)
    (hold : ∀ i k, m i ≤ k → w i (k+1) = w i k)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (r j) i = Γ.val j (e i)) → ∀ k : ∀ i, Fin (m (e i)),
      Num Δ (fun i => (k i).val) → Word Δ (fun i => w (e i) (k i).val) →
      Word Δ (fun i => w (e i) ((k i).val + 1))) :
    Word Γ (fun i => w i (m i)) := by
  let v := fun i k => Codec.nat.put k ++ w i k
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have word : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
  have k : Num Δ Prod.snd := word.headField.congr fun _ => field_zero _ _
  have old : Word Δ (fun z => w z.1 z.2) :=
    (word.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _
  have n : Num Δ (fun z => m z.1) := count.pull Prod.fst some (fun _ _ => rfl)
  have less : Num Δ (fun z => bit (z.2 < m z.1)) :=
    (k.iteLt n (Num.const _ 1) (Num.const _ 0)).congr fun _ => by simp [bit]
  have next : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply cases_word (P := fun z => z.2 < m z.1) less
    · exact step (Δ := Δ.reindex (@Subtype.val _ (fun z => z.2 < m z.1)))
        (fun i => i.val.1) some (fun _ _ => rfl) (fun i => ⟨i.val.2,i.property⟩)
        (k.reindex Subtype.val) (old.reindex Subtype.val)
    exact (old.reindex Subtype.val).congr fun i => (hold _ _ (Nat.le_of_not_gt i.property)).symm
  have h := Word.iterate (v := v) ((Num.const _ 0).put.append start) count
    ((k.add (Num.const _ 1)).put.append next) ((count.add (Num.const _ 1)).add bound)
    (fun i j hj => by
      unfold v
      rw [ List.length_append,Codec.nat_length]
      exact Nat.add_le_add (Nat.add_le_add_right hj 1) (small i j))
  exact (h.afterFields (Num.const _ 1)).congr fun _ => Restrict.after_one _ _

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
