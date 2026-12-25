module

public import GIMachine.First.Wreath.Left

@[expose] public section

/-!
# Formulas for the independent coset
-/

namespace GI.RAM.First.Blocks

open Formula

variable {α : Type} {Γ : Context α} {v : α → View} {i j : α → ℕ} {w : α → Bits}

theorem cross_word (h : Readable Γ v) (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun x => cross (v x) (i x) (j x)) :=
  h.cell hi (h.partner hj)

theorem matched_word (h : Readable Γ v) (hi : Num Γ i) :
    Word Γ (fun x => matched (v x) (i x)) :=
  cross_word h hi hi

theorem present_num (hw : Word Γ w) : Num Γ (fun x => present (w x)) :=
  (hw.iteTop (Word.bit _ true) (Word.const _ [])).length.congr (fun x => by
    unfold present
    split <;> rfl)

theorem leftCount_num (h : Readable Γ v) : Num Γ (fun x => leftCount (v x)) := by
  have singles := length_num (matched_word h.lift (Num.index Γ))
  have pairs := Num.sum' h.arity.lift (present_num
    (cross_word h.lift.lift (Num.index Γ).lift (Num.index Γ.bind)))
  exact Num.sum' h.arity (singles.add pairs)

theorem lifted_word (h : Readable Γ v) (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun x => lifted (v x) (i x) (j x)) := by
  have cell := cross_word h hi hj
  exact cell.iteTop (exchangeRow_word h.degree h.arity hi hj cell (matched_word h hj))
    (Word.const _ [])


private theorem write_rows (formatRow : ℕ → ℕ → ℕ → (ℕ → ℕ) → Bits)
    (fmt : ∀ {a b c : α × ℕ → ℕ} {g : α × ℕ → ℕ → ℕ}, Num Γ.bind a → Num Γ.bind b →
      Num Γ.bind c → Num Γ.bind.bind (fun z => g z.1 z.2) →
      Word Γ.bind (fun z => formatRow (a z) (b z) (c z) (g z))) {s q n : α → ℕ} {f : α → ℕ → ℕ → ℕ}
    (hs : Num Γ s) (hq : Num Γ q) (hi : Num Γ i) (hn : Num Γ n)
    (hf : Num Γ.bind.bind (fun z => f z.1.1 z.1.2 z.2)) :
    Word Γ (fun x => (List.range (n x)).flatMap
      (fun k => formatRow (s x) (q x) (i x) (f x k))) :=
  Word.tabulate hn (f := fun x k => formatRow (s x) (q x) (i x) (f x k))
    (fmt hs.lift hq.lift hi.lift (g := fun z => f z.1 z.2) hf)

private theorem write_singles {s q : α → ℕ} (hs : Num Γ s) (hq : Num Γ q)
    (hi : Num Γ i) (hw : Word Γ w) :
    Word Γ (fun x => (List.range (length (w x))).flatMap
      (fun k => localRow (s x) (q x) (i x) (value (s x) (w x) k))) :=
  write_rows localRow (fun {_ _ _ _} a b c d => localRow_word a b c d) hs hq hi (length_num hw) (f := fun x => value (s x) (w x))
    (value_num hs.lift.lift hw.lift.lift (Num.index Γ).lift (Num.index Γ.bind))

theorem singles_word (h : Readable Γ v) (hi : Num Γ i) :
    Word Γ (fun x => singles (v x) (i x)) :=
  write_singles h.degree h.arity hi (matched_word h hi)

theorem leftRows_word (h : Readable Γ v) : Word Γ (fun x => leftRows (v x)) := by
  unfold leftRows
  apply Word.tabulate h.arity (f := fun x i => singles (v x) i ++
    (List.range (v x).arity).flatMap (lifted (v x) i))
  exact (singles_word h.lift (Num.index Γ)).append
    (Word.tabulate h.arity.lift (f := fun z => lifted (v z.1) z.2)
      (lifted_word h.lift.lift (Num.index Γ).lift (Num.index Γ.bind)))

theorem leftRep_word (h : Readable Γ v) : Word Γ (fun x => leftRep (v x)) := by
  have outer := inverse_num h.arity.lift (f := fun z => (v z.1).partner)
    (h.lift.lift.partner (Num.index Γ.bind)) (Num.index Γ)
  have base := representative_num h.degree.lift.lift (matched_word h.lift outer).lift
    (Num.index Γ.bind)
  exact emit_word (o := fun x => inverse (v x).arity (v x).partner)
    (b := fun x i => representative (v x).degree (matched (v x) i)) h.degree h.arity outer base

theorem left_word (h : Readable Γ v) : Word Γ (fun x => left (v x)) :=
  ((leftCount_num h).put.append (leftRows_word h)).append (leftRep_word h)

end GI.RAM.First.Blocks
