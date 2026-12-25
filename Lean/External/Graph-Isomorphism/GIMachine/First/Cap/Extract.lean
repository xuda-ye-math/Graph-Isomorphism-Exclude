module

public import GIMachine.First.Cap.Host
public import GIMachine.First.Wreath.View

@[expose] public section

/-!
# Supplying the exact ordered columns to the capped image search

The search reads the two dimensions and the source stabilizer list.
Neither the transporter nor the full ambient generators are inserted
in that list. The matrix remains in the original register.
-/

noncomputable section

namespace GI.RAM.First.Cap.Host

open Formula Restrict Tables

variable (x : Host)

def cols := (Packet.columnCodec x.s x.q).list.put x.raw.stabilizers

def cells := (Packet.matrixCodec x.s x.q).put x.raw.cells

def ambient := (Codec.permutation x.s).list.put x.raw.ambient ++ (x.cols ++ x.cells)

def header := Codec.nat.put x.s ++ (Codec.nat.put x.q ++ x.cols)

def data : Data := ⟨x.d,16+x.table.length,x.header⟩

theorem size_num : Num ports s := raw_word.headField.congr (fun _ => field_zero _ _)

theorem rows_num : Num ports q := (raw_word.field (Num.const _ 1)).congr
  (fun y => by rw [Blocks.Raw.encode,field_succ,field_zero])

theorem ambient_word : Word ports ambient := by
  apply ((raw_word.afterFields (Num.const _ 2)).afterFields
    (size_num.add (Num.const _ 1))).congr
  intro y
  rw [Blocks.Raw.encode,after_succ,after_one]
  exact after_perm y.raw.shift y.ambient 0

theorem body_word : Word ports (fun y => y.cols ++ y.cells) :=
  (ambient_word.afterFields (((size_num.add (Num.const _ 1)).mul
    ambient_word.headField).add (Num.const _ 1))).congr
      (fun y => Blocks.after_list y.raw.ambient (y.cols ++ y.cells))

theorem cells_word : Word ports cells :=
  (body_word.afterFields ((((size_num.add rows_num).add (Num.const _ 2)).mul
    body_word.headField).add (Num.const _ 1))).congr
      (fun y => skips_pairs _ _ y.raw.stabilizers y.cells)

theorem cols_word : Word ports cols :=
  (before_word body_word cells_word).congr (fun _ => before_append _ _)

theorem data_word : Word ports (fun y => y.data.query) :=
  d_word.append (((Num.const _ 16).add table_word.length).put.append
    (size_num.put.append (rows_num.put.append cols_word)))

def extract (deg : ℕ) := compile deg 1 data_word (by decide)

theorem header_le : x.header.length ≤ x.raw.encode.length := by
  simp only [header,cols,Blocks.Raw.encode,List.length_append]
  omega

theorem dims_le : x.s+x.q+x.raw.stabilizers.length ≤ x.header.length := by
  simp only [header,cols,Codec.list,List.length_append,Codec.nat_length]
  omega

theorem query_le : x.data.query.length ≤ x.width+17 := by
  have he := x.header_le
  simp only [data,Data.query,Data.suffix,width,List.length_append,Codec.nat_length]
  omega

end GI.RAM.First.Cap.Host
