module

public import GIMachine.First.Restrict.Job

@[expose] public section

/-!
# Assembling a restricted table

Both versions produce exactly the numbered orbit packet. The compressed
version runs the optional-coset compressor on each selected cell before
placing it into the new matrix.
-/

noncomputable section

namespace GI.RAM.First.Restrict

open Formula Tables

variable {α : Type} {Γ : Context α}

theorem vector_word {β : α → Type} {c : (a : α) → Codec (β a)}
    {n : α → ℕ} {f : (a : α) → Fin (n a) → β a} (hn : Num Γ n)
    (he : Word (Γ.bindFin n) (fun z => (c z.1).put (f z.1 z.2))) :
    Word Γ (fun a => ((c a).vector (n a)).put (f a)) := by
  apply (hn.put.append (Word.tabulateFin hn (f := fun a i => (c a).put (f a i)) he)).congr
  intro a
  change _ = Codec.nat.put (List.ofFn (f a)).length ++ (List.ofFn (f a)).flatMap (c a).put
  rw [List.length_ofFn, List.flatMap_def, List.map_ofFn]
  rfl

namespace Job

variable {z : α → Job}

theorem source_word (h : Word Γ (fun a => (z a).query)) :
    Word Γ (fun a => (z a).source.encode) :=
  (h.afterFields (Num.const _ 1)).congr (fun _ => after_one _ _)

theorem center_num (h : Word Γ (fun a => (z a).query)) :
    Num Γ (fun a => (z a).center) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem points_word (h : Word Γ (fun a => (z a).query)) :
    Word Γ (fun a => Codec.nat.list.put (z a).points) :=
  roster_word (source_word h) (center_num h) (fun a => (z a).small)

theorem raw_rows (h : Word Γ (fun a => (z a).query)) :
    Num Γ (fun a => (z a).raw.rows) :=
  (count_num (points_word h)).congr (fun a => (z a).rows)

theorem raw_degree (h : Word Γ (fun a => (z a).query)) :
    Num Γ (fun a => (z a).raw.degree) :=
  (degree_num (source_word h)).congr (fun a => (z a).degree)

theorem entry_word (shorten : Bool) (h : Word Γ (fun a => (z a).query))
    {u v : (a : α) → Fin (z a).raw.rows}
    (hu : Num Γ (fun a => (u a).val)) (hv : Num Γ (fun a => (v a).val)) :
    Word Γ (fun a => (Faithful.Payload.cosetCodec (z a).raw.degree).option.put
      ((finish shorten (z a).raw).body.2 (u a) (v a))) := by
  have old := select_word (source_word h)
    (u := fun a => (z a).old (u a)) (v := fun a => (z a).old (v a))
    (atIndex_num (points_word h) hu) (atIndex_num (points_word h) hv)
  have current := old.congr (fun a => (z a).selected (u a) (v a))
  cases shorten with
  | false => exact current
  | true => exact compact_word (raw_degree h) current

theorem row_word (shorten : Bool) (h : Word Γ (fun a => (z a).query))
    {u : (a : α) → Fin (z a).raw.rows} (hu : Num Γ (fun a => (u a).val)) :
    Word Γ (fun a => ((Faithful.Payload.cosetCodec (z a).raw.degree).option.vector
      (z a).raw.rows).put ((finish shorten (z a).raw).body.2 (u a))) := by
  let n := fun a => (z a).raw.rows
  apply vector_word (c := fun a => (Faithful.Payload.cosetCodec (z a).raw.degree).option)
    (f := fun a => (finish shorten (z a).raw).body.2 (u a)) (raw_rows h)
  exact entry_word shorten (h.liftFin n) (u := fun w => u w.1) (v := Sigma.snd)
    (hu.liftFin n) (Num.finIndex Γ n)

theorem body_word (shorten : Bool) (h : Word Γ (fun a => (z a).query)) :
    Word Γ (fun a => matrix (finish shorten (z a).raw)) := by
  let n := fun a => (z a).raw.rows
  apply vector_word (c := fun a => (Faithful.Payload.cosetCodec (z a).raw.degree).option.vector
    (n a)) (f := fun a => (finish shorten (z a).raw).body.2) (raw_rows h)
  exact row_word shorten (h.liftFin n) (u := Sigma.snd) (Num.finIndex Γ n)

theorem result_word (shorten : Bool) (h : Word Γ (fun a => (z a).query)) :
    Word Γ (fun a => (finish shorten (z a).raw).encode) := by
  have cols := (pairList_word (source_word h) (points_word h)).congr (fun a => (z a).pairs)
  exact (raw_degree h).put.append ((raw_rows h).put.append (cols.append (body_word shorten h)))

end Job

end GI.RAM.First.Restrict
