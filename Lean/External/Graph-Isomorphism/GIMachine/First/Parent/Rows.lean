module

public import GIMachine.First.Restrict.Traversal
public import GIMachine.First.Restrict.Single
public import GIMachine.First.Meet.Rows

@[expose] public section

/-!
# Extracting only the row action of a numbered table

Each selected column is read in the permutation convention of the
packet. The count and ordering of the generators are unchanged.
-/

namespace GI.RAM.First.Parent

open Formula Tables

def rowBits (t : Packet) (i : ℕ) :=
  Meet.writeRow t.rows (fun j => Restrict.second t i j + 1)

def rows (t : Packet) :=
  Codec.nat.put t.rows ++ (Codec.nat.put t.body.1.length ++
    (List.range t.body.1.length).flatMap (rowBits t))

theorem rows_word {α : Type} {Γ : Context α} {t : α → Packet}
    (h : Word Γ (fun a => (t a).encode)) : Word Γ (fun a => rows (t a)) := by
  have n := Restrict.rows_num h
  have c := Restrict.gens_num h
  have f := Restrict.second_num h.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  have row := n.lift.put.append (Word.tabulate' n.lift (f.add (Num.const _ 1)).put)
  exact n.put.append (c.put.append (Word.tabulate' c row))

structure Projection where
  program : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ (k : ℕ) (t : Packet) (u : State), high k u →
    RunsTo (program k) (u.set 0 t.encode) (u.set 0 (rows t)) (A*(t.encode.length+1)^b)

noncomputable def projection : Projection := Classical.choice (by
  obtain ⟨P,A,b,run⟩ := Restrict.single_program (rows_word (Restrict.input Packet.encode))
  exact ⟨P,A,b,run⟩)

end GI.RAM.First.Parent
