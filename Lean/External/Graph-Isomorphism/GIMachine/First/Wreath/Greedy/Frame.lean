module

public import GIMachine.First.Wreath.Greedy.Walk

@[expose] public section

/-!
# Reading the unmatched packet

The leading and body surround the future matching field. The walk
uses only the matrix inside the body and the two header numbers.
-/

namespace GI.RAM.First.Blocks.Greedy

open GI.Tables GI.Faithful Formula

namespace Instance

variable (v : Instance)

def wire := v.input.encode

def leading :=
  Codec.nat.put v.degree ++ (Codec.nat.put v.arity ++
    (Codec.permutation v.degree).put v.input.shift)

def matrix := (Packet.matrixCodec v.degree v.arity).put v.input.cells

def columns := (Packet.columnCodec v.degree v.arity).list.put v.input.stabilizers ++ v.matrix

def body := (Codec.permutation v.degree).list.put v.input.ambient ++ v.columns

theorem wire_eq : v.wire = v.leading ++ v.body := by
  simp only [wire,Raw.encode,leading,body,columns,matrix,List.append_assoc]

theorem access :
    afterFields (afterFields v.wire 2) (v.degree+1) = v.body := by
  rw [wire,Raw.encode,Restrict.after_succ,Restrict.after_one]
  exact Restrict.after_perm v.input.shift v.body 0

theorem cell (i j : Fin v.arity) :
    Restrict.cell v.degree v.arity v.matrix i.val j.val =
      Meet.tag (v.input.cells i j) :=
  Restrict.cell_eq ⟨v.degree,v.arity,[],v.input.cells⟩ i j

end Instance

variable {α : Type} {Γ : Context α} {v : α → Instance}

theorem degree_num (hw : Word Γ (fun x => (v x).wire)) :
    Num Γ (fun x => (v x).degree) :=
  hw.headField.congr (fun _ => field_zero _ _)

theorem arity_num (hw : Word Γ (fun x => (v x).wire)) :
    Num Γ (fun x => (v x).arity) :=
  (hw.field (Num.const _ 1)).congr (fun x => by
    rw [Instance.wire,Raw.encode,field_succ,field_zero])

theorem body_word (hw : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => (v x).body) :=
  ((hw.afterFields (Num.const _ 2)).afterFields ((degree_num hw).add (Num.const _ 1))).congr
    (fun _ => Instance.access _)

theorem leading_word (hw : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => (v x).leading) :=
  (Restrict.before_word hw (body_word hw)).congr (fun x => by
    rw [Instance.wire_eq,Restrict.before_append])

theorem columns_word (hw : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => (v x).columns) := by
  have b := body_word hw
  have skip := (((degree_num hw).add (Num.const _ 1)).mul b.headField).add (Num.const _ 1)
  exact (b.afterFields skip).congr (fun x => after_list _ _)

theorem matrix_word (hw : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => (v x).matrix) := by
  have c := columns_word hw
  have stride := ((degree_num hw).add (arity_num hw)).add (Num.const _ 2)
  exact (c.afterFields ((stride.mul c.headField).add (Num.const _ 1))).congr
    (fun x => Restrict.skips_pairs _ _ _ _)

end GI.RAM.First.Blocks.Greedy
