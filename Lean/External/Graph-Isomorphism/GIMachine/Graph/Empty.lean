module

public import GIMachine.Encoding.Unary
public import GIModel.MainStatements
public import GIModel.Lengths

@[expose] public section

/-!
# Isolating order zero with a bit test

The first input bit is the leading bit of the unary order. The wrapper
inspects that bit without consuming it. All later code still sees the
original input.
-/

namespace GI.RAM

def emptyAnswer : Program := .seq (.op (.push 1 false)) (.op (.push 1 true))

def withEmpty (positive : Program) : Program :=
  .branch (.top 0) positive emptyAnswer

theorem initial_order_test {n : Nat} (r s : Rows n) :
    Test.eval (State.initial (encodeInput r s)) (.top 0) = decide (0 < n) := by
  simp only [Test.eval, State.initial, ↓reduceIte, encodeInput, wire_unary]
  cases n with
  | zero => rfl
  | succ k => simp [ones_succ]

theorem empty_length (r s : Rows 0) : (encodeInput r s).length = 3 := by
  rw [input_length_eq]
  have e (t : Rows 0) : ((Codec.rows 0).put t).length = 1 := rfl
  rw [e, e]

theorem empty_run (p : Program) (r s : Rows 0) :
    RunsIn (withEmpty p) (encodeInput r s) ((Codec.answer 0).put (some (Equiv.refl _))) 9 := by
  have body := (Executes.op (State.initial (encodeInput r s)) (.push 1 false)).seq
    (Executes.op _ (.push 1 true))
  have h := Executes.choose_no (b := .top 0) (p := p) (by rw [initial_order_test]; rfl) body
  refine ⟨_, _, h.halts, rfl, ?_⟩
  rw [empty_length]
  exact le_rfl

theorem positive_run {n : Nat} (p : Program) (r s : Rows n) (hn : 0 < n)
    {out : Bits} {limit : Nat} (h : RunsIn p (encodeInput r s) out limit) :
    RunsIn (withEmpty p) (encodeInput r s) out (limit + 1) := by
  obtain ⟨c, t, run, he, hc⟩ := h
  refine ⟨1 + c, t, Halts.next ?_ run, he, by omega⟩
  simp [withEmpty, step, initial_order_test, hn]

end GI.RAM
