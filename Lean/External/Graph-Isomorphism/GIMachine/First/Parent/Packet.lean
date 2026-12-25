module

public import GIMachine.First.Parent.Locate
public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# The parent map and the original table share a single input

The first two fields are the number of parents and the number of
rows. The remaining prefix contains one zero-based parent per row.
-/

namespace GI.RAM.First.Parent

open Formula Tables

structure Data where
  table : Packet
  count : ℕ
  labels : Fin table.rows → ℕ

namespace Data

variable (t : Data)

def wire := (Codec.nat.put t.count ++ (Codec.nat.vector t.table.rows).put t.labels) ++
  t.table.encode

theorem wire_eq :
    t.wire = Codec.nat.put t.count ++ (Codec.nat.put t.table.rows ++
      (fields (List.ofFn t.labels) ++ t.table.encode)) := by
  change (Codec.nat.put t.count ++ (Codec.nat.put (List.ofFn t.labels).length ++
    fields (List.ofFn t.labels))) ++ t.table.encode = _
  rw [List.length_ofFn,List.append_assoc,List.append_assoc]

theorem lookup_eq (i : Fin t.table.rows) : lookup t.wire i.val = t.labels i := by
  rw [lookup,wire_eq,field_succ,field_succ]
  obtain ⟨xs,rest,hx,he⟩ := fields_at (List.ofFn t.labels) i.val (by simp)
  rw [he,List.append_assoc,List.append_assoc,field_of_eq rfl hx,List.getElem_ofFn]

theorem after : afterFields t.wire (field t.wire 1+2) = t.table.encode := by
  rw [wire_eq,field_succ,field_zero,Restrict.after_succ,Restrict.after_succ]
  simpa only [Nat.add_zero,List.length_ofFn,afterFields] using
    Restrict.after_unary (List.ofFn t.labels) t.table.encode 0

variable {α : Type} {Γ : Context α} {q : α → Data}

theorem count_num (h : Word Γ (fun a => (q a).wire)) :
    Num Γ (fun a => (q a).count) :=
  h.headField.congr (fun a => by rw [wire_eq,field_zero])

theorem table_word (h : Word Γ (fun a => (q a).wire)) :
    Word Γ (fun a => (q a).table.encode) :=
  (h.afterFields ((h.field (Num.const _ 1)).add (Num.const _ 2))).congr
    (fun a => (q a).after)

end Data

end GI.RAM.First.Parent
