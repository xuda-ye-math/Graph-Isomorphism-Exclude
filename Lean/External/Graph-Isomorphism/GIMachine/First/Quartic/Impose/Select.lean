module

public import GIMachine.First.Labels.Transform
public import GIMachine.First.Listed.Pack.Word
public import GIMachine.First.Stage.Grid
public import GIMachine.First.Matrix.Vector

@[expose] public section

/-!
# Selecting a conjunction from an encoded array of lists

A row contains a length field before each list of constraints. Skipping
a conjunction, a row or a run of rows never increases the unread suffix.
The selection code also works for lists of unequal lengths.
-/

namespace GI.RAM.First.Quartic.Impose

open Formula Restrict GI.Tables GI.Faithful

abbrev Cell (p : ℕ) := Answer (Perm p)
abbrev cellCodec (p : ℕ) := (Payload.cosetCodec p).option

def skip (p : ℕ) (w : Bits) := vectorSuffix (dropCell p) w (field w 0)

theorem skip_list (p : ℕ) : Skips (cellCodec p).list (skip p) := by
  intro xs tail
  change skip p ((Codec.nat.put xs.length ++ xs.flatMap (cellCodec p).put) ++ tail) = _
  rw [skip,List.append_assoc,field_zero,vectorSuffix,after_one]
  exact (skips_cell p).many xs tail

theorem skip_short (p : ℕ) (w : Bits) : (skip p w).length ≤ w.length :=
  (iter_length (dropCell_length p) (afterFields w 1) _).trans (afterFields_length _ _)

theorem vector_put {β : Type} {m : ℕ} (c : Codec β) (v : Fin m → β) :
    (c.vector m).put v = Codec.nat.put m ++ (List.finRange m).flatMap (fun i => c.put (v i)) := by
  rw [Matrix.vector_bits,List.ofFn_eq_map,List.flatMap_def]

def cellLists {p m : ℕ} (v : Fin m → Fin m → List (Cell p)) :=
  Codec.nat.put m ++ Stage.gridBits (fun i j => (cellCodec p).list.put (v i j))

theorem cells_eq {p m : ℕ} (v : Fin m → Fin m → List (Cell p)) :
    cellLists v = (((cellCodec p).list.vector m).vector m).put v := by
  rw [cellLists,Stage.gridBits,vector_put]
  simp only [vector_put]
  rfl

def select (p m : ℕ) (w : Bits) (i j : ℕ) :=
  let row := vectorSuffix (vectorSkip (skip p) m) w i
  let entry := vectorSuffix (skip p) row j
  before entry (skip p entry)

theorem select_eq {p m : ℕ} (v : Fin m → Fin m → List (Cell p)) (i j : Fin m) :
    select p m (cellLists v) i.val j.val = (cellCodec p).list.put (v i j) := by
  obtain ⟨tail, e⟩ := ((skip_list p).vector m).suffix v [] i
  rw [List.append_nil] at e
  unfold select
  rw [cells_eq,e]
  exact (skip_list p).record _ tail j

section

variable {α : Type} {Γ : Context α} {p m i j : α → ℕ} {w : α → Bits}

theorem skip_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun a => skip (p a) (w a)) :=
  skipCells_word hp hw hw.headField

theorem skip_many (hp : Num Γ p) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => vectorSuffix (skip (p a)) (w a) (i a)) := by
  let v := fun a n => (skip (p a))^[n] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hi _ hw.length
  · intro a n _
    exact (iter_length (skip_short _) _ n).trans (afterFields_length _ _)
  · have hp' : Num Δ (fun z => p z.1) := hp.pull Prod.fst some (fun _ _ => rfl)
    exact (skip_word hp' (Word.input Δ none)).congr (fun _ =>
      (Function.iterate_succ_apply' ..).symm)

theorem skip_rows (hp : Num Γ p) (hm : Num Γ m) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => vectorSuffix (vectorSkip (skip (p a)) (m a)) (w a) (i a)) := by
  let v := fun a n => (vectorSkip (skip (p a)) (m a))^[n] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hi _ hw.length
  · intro a n _
    have h (b : Bits) : (vectorSkip (skip (p a)) (m a) b).length ≤ b.length :=
      (iter_length (skip_short _) _ _).trans (afterFields_length _ _)
    exact (iter_length h _ n).trans (afterFields_length _ _)
  · have hp' : Num Δ (fun z => p z.1) := hp.pull Prod.fst some (fun _ _ => rfl)
    have hm' : Num Δ (fun z => m z.1) := hm.pull Prod.fst some (fun _ _ => rfl)
    exact (skip_many hp' (Word.input Δ none) hm').congr (fun z =>
      (Function.iterate_succ_apply' (vectorSkip (skip (p z.1)) (m z.1)) z.2
        (afterFields (w z.1) 1)).symm)

theorem select_word (hp : Num Γ p) (hm : Num Γ m) (hw : Word Γ w)
    (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun a => select (p a) (m a) (w a) (i a) (j a)) := by
  have h := skip_many hp (skip_rows hp hm hw hi) hj
  exact before_word h (skip_word hp h)

end
end GI.RAM.First.Quartic.Impose
