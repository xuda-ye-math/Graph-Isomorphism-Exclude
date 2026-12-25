module

public import GIMachine.First.Restrict.Shift
public import GIMachine.First.Request.Prepare
public import GIMachine.Graph.Rooted.Formula.Assign

@[expose] public section

/-!
# A single input and output register for formulas

A fixed compiled program is relocated only after obtaining its polynomial
bound, so the exponent and coefficient are uniform in the caller's number
of saved registers.
-/

namespace GI.RAM.First.Restrict

open Formula

variable {α : Type}

def single (u : α → Bits) : Context α := ⟨Unit, fun _ => u⟩

theorem input (u : α → Bits) : Word (single u) u := Word.input _ ()

def blank (s : State) : State := ⟨fun _ => [], s.mem⟩

theorem embed_input {k : ℕ} (s : State) (hh : high k s) (u : Bits) :
    Shift.embed (29+k) s ((blank s).set 0 u) = s.set 0 u := by
  rw [Shift.write, show Shift.loc (29+k) 0 = 0 from rfl]
  simp only [Shift.embed, blank, State.set, State.mk.injEq, and_true]
  funext i
  split_ifs <;> first | rfl | exact (hh i (by omega)).symm

theorem single_program {u v : α → Bits} (h : Word (single u) v) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (a : α) (s : State), high k s →
      RunsTo (P k) (s.set 0 (u a)) (s.set 0 (v a)) (A*((u a).length+1)^b) := by
  obtain ⟨p, _, ⟨A,b,price⟩, run⟩ := h.assign (fun _ => 0) (base := 1)
    (dst := 0) (fun _ => by decide) (by decide)
  refine ⟨fun k => Shift.code (29+k) p, A, b, ?_⟩
  intro k a s hh
  have result := run ((blank s).set 0 (u a)) a (u a).length
    (fun _ => State.set_here ..) (fun _ => le_rfl) (by simp)
    (fun i hi => by rw [State.set_other _ (by omega : i ≠ 0)]; rfl)
  rw [State.set_set] at result
  have shifted := Shift.run (29+k) s (result.mono (price _))
  rw [embed_input s hh, embed_input s hh] at shifted
  exact shifted

end GI.RAM.First.Restrict
