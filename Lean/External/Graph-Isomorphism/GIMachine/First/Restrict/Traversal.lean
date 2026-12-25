module

public import GIMachine.First.Restrict.Rounds

@[expose] public section

/-!
# Compiling orbit traversal

The packet stays read-only. The temporary state consists of a count
followed by the current roster of zero-based original row positions.
-/

namespace GI.RAM.First.Restrict

open Tables Formula Graph.Rooted.Packet

variable {α : Type} {Γ : Context α} {t : α → Tables.Packet} {n i j v : α → ℕ}

theorem seek_num {f : α → ℕ → ℕ} (hn : Num Γ n) (hf : Num Γ.bind (fun z => f z.1 z.2))
    (hv : Num Γ v) : Num Γ (fun a => seek (n a) (f a) (v a)) :=
  Num.sum' hn (hf.iteEq hv.lift (Num.index Γ) (Num.const _ 0))

theorem first_num (h : Word Γ (fun a => (t a).encode)) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => first (t a) (i a) (j a)) :=
  readFirst_num (degree_num h) (rows_num h) (columns_word h) hi hj

theorem second_num (h : Word Γ (fun a => (t a).encode)) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => second (t a) (i a) (j a)) :=
  readSecond_num (degree_num h) (rows_num h) (columns_word h) hi hj

theorem gens_num (h : Word Γ (fun a => (t a).encode)) :
    Num Γ (fun a => (t a).body.1.length) :=
  (columns_word h).headField.congr (fun a => readCount_eq (t a).body.1)

theorem children_word (h : Word Γ (fun a => (t a).encode)) (hv : Num Γ v) :
    Word Γ (fun a => fields (children (t a) (v a))) := by
  have f := second_num h.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  have pos := seek_num (f := fun z : α × ℕ => second (t z.1) z.2) (rows_num h).lift f hv.lift
  have neg := second_num h.lift (Num.index Γ) hv.lift
  apply ((Word.tabulate' (gens_num h) pos.put).append
    (Word.tabulate' (gens_num h) neg.put)).congr
  intro a
  rw [children, fields, List.flatMap_append, List.flatMap_map, List.flatMap_map]

variable {xs : α → List ℕ}

theorem expand_word (h : Word Γ (fun a => (t a).encode))
    (hl : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Word Γ (fun a => Codec.nat.list.put (expand (t a) (xs a))) := by
  let n := fun a => (xs a).length
  have q := get_num (xs := fun z : Σ a, Fin (n a) => xs z.1) (hl.liftFin n)
    (i := Sigma.snd) (Num.finIndex Γ n)
  have body := flatMap_word (l := xs) (f := fun a y => fields (children (t a) y))
    (count_num hl) (children_word (h.liftFin n) q)
  have len := (count_num hl).mul ((Num.const _ 1).add ((Num.const _ 2).mul (gens_num h)))
  apply (len.put.append ((hl.afterFields (Num.const Γ 1)).append body)).congr
  intro a
  change Codec.nat.put _ ++ (afterFields (Codec.nat.put (xs a).length ++ fields (xs a)) 1 ++ _) =
    Codec.nat.put (expand (t a) (xs a)).length ++ fields (expand (t a) (xs a))
  rw [expand_length, after_one, expand]
  simp only [fields, List.flatMap_append, List.flatMap_assoc]

theorem roster_word (h : Word Γ (fun a => (t a).encode)) (hi : Num Γ i)
    (small : ∀ a k, (Codec.nat.list.put (rounds (t a) (i a) k)).length ≤ limit (t a).rows) :
    Word Γ (fun a => Codec.nat.list.put (roster (t a) (i a))) := by
  let v := fun a k => Codec.nat.list.put (rounds (t a) (i a) k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hx := rows_num h
  have hb := (hx.add (Num.const Γ 1)).add (hx.mul hx)
  refine Word.iterate (v := v) ?_ hx ?_ hb (fun a k _ => small a k)
  · apply ((Num.const Γ 1).put.append hi.put).congr
    intro a
    change _ = Codec.nat.put 1 ++ (Codec.nat.put (i a) ++ [])
    rw [List.append_nil]
  · have h' : Word Δ (fun z => (t z.1).encode) := h.pull Prod.fst some (fun _ _ => rfl)
    exact distinct_word (expand_word h' (xs := fun z : α × ℕ => rounds (t z.1) (i z.1) z.2)
      (Word.input Δ none))

end GI.RAM.First.Restrict
