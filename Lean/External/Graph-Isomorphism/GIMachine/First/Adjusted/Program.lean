module

public import GIMachine.First.Adjusted.Grid
public import GIMachine.First.Adjusted.Columns
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# The two register-zero programs

The reduced list is a logical output witness. The forward program
can read only the uncompressed aligned packet. In the reverse
direction it reads this packet followed by an arbitrary answer.
-/

namespace GI.RAM.First.Adjusted

open GI.Tables GI.Faithful Formula

structure Forward where
  s : ℕ
  q : ℕ
  raw : Blocks.Raw s q
  reduced : Tables.Columns s q
  valid : Reduction raw.stabilizers reduced

namespace Forward

def input (a : Forward) := a.raw.encode

def result (a : Forward) : Tables.Packet := ⟨a.s,a.q,a.reduced,adjusted a.raw⟩

def output (a : Forward) := a.result.encode

theorem output_word : Word (Restrict.single input) output := by
  have h : Word (Restrict.single input) (fun a => a.raw.encode) := Restrict.input input
  have e : Word (Restrict.single input) (fun a => a.raw.encode ++ []) :=
    h.congr (fun _ => (List.append_nil _).symm)
  have pairs := reduced_word valid (header_word e)
  exact (degree_num e).put.append ((arity_num e).put.append (pairs.append (adjusted_word h)))

theorem program_exists : ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (a : Forward) (u : State),
    high k u → RunsTo (P k) (u.set 0 a.input) (u.set 0 a.output)
      (A * (a.input.length+1)^b) :=
  Restrict.single_program output_word

end Forward

structure Back where
  s : ℕ
  q : ℕ
  raw : Blocks.Raw s q
  answer : Answer (Perm s)

namespace Back

def input (a : Back) := a.raw.encode ++ Meet.tag a.answer

def output (a : Back) := Meet.tag (Fixed.shift a.raw.shift a.answer)

theorem output_word : Word (Restrict.single input) output := by
  have h : Word (Restrict.single input) (fun a => a.raw.encode ++ Meet.tag a.answer) :=
    Restrict.input input
  exact (shift_word false (degree_num h) (transporter_word h) (suffix_word h)).congr
    (fun a => shift_eq a.raw.shift false a.answer)

theorem program_exists : ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (a : Back) (u : State),
    high k u → RunsTo (P k) (u.set 0 a.input) (u.set 0 a.output)
      (A * (a.input.length+1)^b) :=
  Restrict.single_program output_word

end Back

end GI.RAM.First.Adjusted
