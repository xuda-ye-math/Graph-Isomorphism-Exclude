module

public import GIMachine.First.Parent.Packet
public import GIMachine.First.Restrict.Traversal
public import GIMachine.First.Request.Fields

@[expose] public section

/-!
# Reading the two coordinated column headers

An instance groups three permutations of each generator. Only the two
visible projections, onto faithful and lower rows and onto faithful
and upper rows, are supplied. The third projection will be assembled
from them by the program.
-/

namespace GI.RAM.First.Align

open Formula Tables
open GI.Faithful (Perm)

structure Bundle where
  s : ℕ
  n : ℕ
  m : ℕ
  a : Fin m
  b : Fin m
  labels : Fin n → ℕ
  generators : List (Perm s × Perm n × Perm m)
  cells : Matrix s n

namespace Bundle

variable (z : Bundle)

def upper : Tables.Columns z.s z.m := z.generators.map fun g => (g.1,g.2.2)

def lower : Tables.Columns z.s z.n := z.generators.map fun g => (g.1,g.2.1)

def joint : Tables.Columns z.n z.m := z.generators.map Prod.snd

def table : Packet := ⟨z.s,z.n,z.lower,z.cells⟩

def data : Parent.Data := ⟨z.table,z.m,z.labels⟩

def top := (Packet.columnCodec z.s z.m).list.put z.upper

def wire := Codec.nat.put z.a.val ++ (Codec.nat.put z.b.val ++
  (Request.header z.upper ++ z.data.wire))

theorem wire_eq :
    z.wire = Codec.nat.put z.a.val ++ (Codec.nat.put z.b.val ++
      (Codec.nat.put z.s ++ (Codec.nat.put z.m ++ (z.top ++ z.data.wire)))) := by
  rw [wire,Request.header,List.append_assoc,List.append_assoc]
  rfl

theorem header_eq : Request.header z.upper = Codec.nat.put z.s ++ (Codec.nat.put z.m ++ z.top) :=
  rfl

theorem start_eq : afterFields z.wire 4 = z.top ++ z.data.wire := by
  rw [wire_eq,Restrict.after_succ,Restrict.after_succ,Restrict.after_succ,Restrict.after_one]

theorem read_data :
    Restrict.dropPairs z.s z.m (afterFields z.wire 4) = z.data.wire := by
  rw [start_eq]
  exact Restrict.skips_pairs _ _ _ _

variable {α : Type} {Γ : Context α} {v : α → Bundle}

theorem a_num (h : Word Γ (fun x => (v x).wire)) : Num Γ (fun x => (v x).a.val) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem b_num (h : Word Γ (fun x => (v x).wire)) : Num Γ (fun x => (v x).b.val) :=
  (h.field (Num.const _ 1)).congr (fun _ => by rw [wire_eq,field_succ,field_zero])

theorem s_num (h : Word Γ (fun x => (v x).wire)) : Num Γ (fun x => (v x).s) :=
  (h.field (Num.const _ 2)).congr (fun _ => by rw [wire_eq,field_succ,field_succ,field_zero])

theorem m_num (h : Word Γ (fun x => (v x).wire)) : Num Γ (fun x => (v x).m) :=
  (h.field (Num.const _ 3)).congr
    (fun _ => by rw [wire_eq,field_succ,field_succ,field_succ,field_zero])

theorem data_word (h : Word Γ (fun x => (v x).wire)) : Word Γ (fun x => (v x).data.wire) := by
  have pre := h.afterFields (Num.const _ 4)
  have stride := ((s_num h).add (m_num h)).add (Num.const _ 2)
  exact (pre.afterFields ((stride.mul pre.headField).add (Num.const _ 1))).congr
    (fun x => (v x).read_data)

theorem top_word (h : Word Γ (fun x => (v x).wire)) : Word Γ (fun x => (v x).top) :=
  (Restrict.before_word (h.afterFields (Num.const _ 4)) (data_word h)).congr
    (fun x => by rw [start_eq,Restrict.before_append])

theorem table_word (h : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => (v x).table.encode) :=
  Parent.Data.table_word (data_word h)

end Bundle

end GI.RAM.First.Align
