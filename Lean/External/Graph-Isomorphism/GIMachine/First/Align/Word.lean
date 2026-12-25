module

public import GIMachine.First.Align.Grid
public import GIMachine.First.Align.Joint
public import GIMachine.First.Align.Roster
public import GIMachine.First.Restrict.Single

@[expose] public section

/-!
# A single compiled alignment program

The two Schreier results and the child roster are materialized once.
The grid and the stabilizer writer repeatedly read these saved values.
No recomputation of a transporter is needed inside either loop.
-/

namespace GI.RAM.First.Align.Bundle

open Formula

def output (z : Bundle) :=
  combine z.table z.roster (reply z.upper z.a z.b) (reply z.joint z.a z.b)

theorem output_word {α : Type} {Γ : Context α} {z : α → Bundle}
    (h : Word Γ (fun x => (z x).wire)) : Word Γ (fun x => (z x).output) := by
  let A := fun x => reply (z x).upper (z x).a (z x).b
  let B := fun x => reply (z x).joint (z x).a (z x).b
  let X := fun x => Codec.nat.list.put (z x).roster
  let Δ := Γ.adjoin A
  let Λ := Δ.adjoin B
  let Ξ := Λ.adjoin X
  apply (faithful_word h).letWord
  have hd : Word Δ (fun x => (z x).wire) := h.pull id some (fun _ _ => rfl)
  apply (row_word hd).letWord
  have hl : Word Λ (fun x => (z x).wire) := hd.pull id some (fun _ _ => rfl)
  apply (roster_word hl).letWord
  have he : Word Ξ (fun x => (z x).wire) := hl.pull id some (fun _ _ => rfl)
  have ha : Word Ξ A := Word.input Ξ (some (some none))
  have hb : Word Ξ B := Word.input Ξ (some none)
  have hx : Word Ξ X := Word.input Ξ none
  exact combine_word (table_word he) (xs := fun x => (z x).roster) hx ha hb

theorem program_exists :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (q : Bundle) (s : State), high k s →
      RunsTo (P k) (s.set 0 q.wire) (s.set 0 q.output) (A*(q.wire.length+1)^b) :=
  Restrict.single_program (output_word (Restrict.input wire))

end GI.RAM.First.Align.Bundle
