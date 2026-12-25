module

public import GIMachine.First.Parent.Packet
public import GIMachine.First.Restrict.Traversal
public import GIMachine.First.Meet.Rows
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# Compiling upper generator columns

The first component retains the faithful permutation. To calculate the
second, find the first row of a parent, read its image in the supplied
generator column and look up the parent of that image. All indices
inside the formula are zero based.
-/

namespace GI.RAM.First.Parent.Data

open Formula

variable (t : Data)

def rowImage (i j : ℕ) :=
  lookup t.wire (Restrict.second t.table i (locate t.table.rows (lookup t.wire) j))

def pairBits (i : ℕ) :=
  Meet.writeRow t.table.degree (fun j => Restrict.first t.table i j + 1) ++
    Meet.writeRow t.count (fun j => t.rowImage i j + 1)

def upper :=
  Codec.nat.put t.table.degree ++ (Codec.nat.put t.count ++
    (Codec.nat.put t.table.body.1.length ++
      (List.range t.table.body.1.length).flatMap t.pairBits))

def target := t.upper ++ t.wire

variable {α : Type} {Γ : Context α} {q : α → Data} {i j : α → ℕ}

theorem rowImage_num (h : Word Γ (fun a => (q a).wire)) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => (q a).rowImage (i a) (j a)) := by
  have pkt := table_word h
  exact lookup_num h
    (Restrict.second_num pkt hi (locate_num (Restrict.rows_num pkt) h hj))

theorem upper_word (h : Word Γ (fun a => (q a).wire)) :
    Word Γ (fun a => (q a).upper) := by
  have pkt := table_word h
  have row := Num.index Γ
  have col := Num.index Γ.bind
  have left := Restrict.first_num pkt.lift.lift row.lift col
  have right := rowImage_num h.lift.lift row.lift col
  have u := Restrict.degree_num pkt
  have v := count_num h
  have c := Restrict.gens_num pkt
  have firstCol := u.lift.put.append (Word.tabulate' u.lift (left.add (Num.const _ 1)).put)
  have secondCol := v.lift.put.append (Word.tabulate' v.lift (right.add (Num.const _ 1)).put)
  exact u.put.append (v.put.append (c.put.append (Word.tabulate' c (firstCol.append secondCol))))

theorem program_exists :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (q : Data) (s : State), high k s →
      RunsTo (P k) (s.set 0 q.wire) (s.set 0 q.target) (A*(q.wire.length+1)^b) := by
  have h := Restrict.input wire
  exact Restrict.single_program ((upper_word h).append h)

end GI.RAM.First.Parent.Data
