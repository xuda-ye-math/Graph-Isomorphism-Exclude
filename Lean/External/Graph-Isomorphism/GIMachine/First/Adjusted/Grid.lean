module

public import GIMachine.First.Adjusted.Read
public import GIMachine.First.Adjusted.Shift
public import GIMachine.First.Align.Matrix

@[expose] public section

/-!
# Applying the inverse alignment to every cell

The row and column counters stay on the child domain. The permutation
in the representative is evaluated on the faithful domain, whose
degree can be unrelated to the number of children.
-/

namespace GI.RAM.First.Adjusted

open GI.Tables GI.Faithful Formula

variable {s q : ℕ} (v : Blocks.Raw s q)

def adjusted : Matrix s q := fun i j => Fixed.shift v.shift⁻¹ (v.cells i j)

variable {α : Type} {Γ : Context α} {s q : α → ℕ}
    {v : (a : α) → Blocks.Raw (s a) (q a)}

theorem adjusted_word (h : Word Γ (fun a => (v a).encode)) :
    Word Γ (fun a => (Packet.matrixCodec (s a) (q a)).put (adjusted (v a))) := by
  have e : Word Γ (fun a => (v a).encode ++ []) := h.congr
    (fun a => (List.append_nil _).symm)
  have hs := degree_num e
  have hq := arity_num e
  have hu := transporter_word e
  have hg : Word Γ (fun a => grid (v a)) :=
    (matrixRest_word e).congr (fun _ => List.append_nil _)
  have cell := Restrict.cell_word hs.lift.lift hq.lift.lift hg.lift.lift
    (Num.index Γ).lift (Num.index Γ.bind)
  have tag := shift_word true hs.lift.lift hu.lift.lift cell
  apply (hq.put.append (Word.tabulate' hq (hq.lift.put.append
    (Word.tabulate' hq.lift tag)))).congr
  intro a
  apply Align.matrix_tabulate (Payload.cosetCodec (s a)).option
  intro i j
  have hc : Restrict.cell (s a) (q a) (grid (v a)) i.val j.val = Meet.tag ((v a).cells i j) :=
    Restrict.cell_eq ⟨s a,q a,[],(v a).cells⟩ i j
  rw [hc]
  exact shift_eq (v a).shift true ((v a).cells i j)

end GI.RAM.First.Adjusted

