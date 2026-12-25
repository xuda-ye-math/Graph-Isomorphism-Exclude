module

public import GIMachine.First.Restrict.Job

@[expose] public section

/-!
# Hierarchy loop control and its final cell

A one-bit prefix signals whether a nontrivial layer remains. At the
root, the sole entry is read and compressed exactly once. Both routines
leave the surrounding orbit frame untouched.
-/

noncomputable section

namespace GI.RAM.First.Level

open Formula Restrict Tables

structure Routine {α : Type} (u v : α → Bits) where
  code : ℕ → Program
  A : ℕ
  b : ℕ
  run : ∀ k a s, high k s → s.reg 0 = u a →
    RunsTo (code k) s (s.set 0 (v a)) (A*((u a).length+1)^b)

def compile {α : Type} {u v : α → Bits} (h : Word (single u) v) : Routine u v :=
  Classical.choice (by
    obtain ⟨P,A,b,hp⟩ := single_program h
    refine ⟨P,A,b,?_⟩
    intro k a s hh hu
    have he := hp k a s hh
    rwa [s.set_eq hu] at he)

def marked (t : Packet) := decide (1 < t.rows) :: t.encode

theorem mark_word : Word (single Packet.encode) marked := by
  have old := input Packet.encode
  have test := Word.iteLt (Num.const _ 1) (rows_num (t := id) old)
    (Word.const _ [true]) (Word.const _ [false])
  apply (test.append old).congr
  intro t
  by_cases h : 1 < t.rows <;> simp [marked,h]

def marker := compile mark_word

structure Root where
  degree : ℕ
  cols : Columns degree 1
  grid : Matrix degree 1

def Root.table (z : Root) : Packet := ⟨z.degree,1,z.cols,z.grid⟩

def Root.bits (z : Root) := z.table.encode

def Root.answer (z : Root) := compactBits (z.grid 0 0)

theorem root_word : Word (single Root.bits) Root.answer := by
  have old := input Root.bits
  have selected := select_word (t := Root.table) old
    (u := fun _ => (0 : Fin 1)) (v := fun _ => (0 : Fin 1))
    (Num.const _ 0) (Num.const _ 0)
  exact compact_word (degree_num (t := Root.table) old) selected

def finish := compile root_word

def pop := Program.op (.pop 0)

theorem pop_run (b : Bool) (w : Bits) (s : State) :
    RunsTo pop (s.set 0 (b :: w)) (s.set 0 w) 1 := by
  have h := Executes.op (s.set 0 (b :: w)) (.pop 0)
  rw [Op.apply,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

end GI.RAM.First.Level
