module

public import GIMachine.Window.Accumulate
public import GIMachine.Window.Tags

@[expose] public section

/-!
# Restoring one positive permutation label

The compiled array has zero-based binary entries. Each restored label
is one-based unary, prefixed to register six. Register five receives
one count bit. All digit scratch registers are restored.
-/

namespace GI.RAM.Window

def clearDigits (s : State) := s.reg 2 = [] ∧ s.reg 3 = [] ∧ s.reg 4 = []

def emitLabel := Program.seq (prependUnary 3 6)
  (.seq (.op (.push 6 true)) (.op (.push 5 true)))

theorem emitLabel_run (s : State) (n : ℕ) (h : s.reg 3 = ones n) :
    Executes emitLabel s (((s.set 3 []).set 5 (true :: s.reg 5)).set 6
      (Codec.nat.put (n+1) ++ s.reg 6)) (5*n+7) := by
  have he := (prependUnary_exec s (show 3 ≠ 6 by decide) n h).seq
    ((Executes.op _ (.push 6 true)).seq (Executes.op _ (.push 5 true)))
  simp (disch := decide) only [Op.cost,Op.apply,State.set_here,State.set_other,set_order,
    State.set_set] at he
  rw [show 5*n+7 = 1+(5*n+3)+(1+1+1) by omega,wire_unary,ones_succ,List.cons_append]
  rw [wire_unary] at he
  exact he

def readLabel := Program.seq readNumber emitLabel

theorem readLabel_run (s : State) (n : ℕ) (w : Bits) (h : s.reg 0 = numeral n ++ w)
    (hd : clearDigits s) :
    RunsTo readLabel s (((s.set 0 w).set 5 (true :: s.reg 5)).set 6
      (Codec.nat.put (n+1) ++ s.reg 6)) (50*(n+1)^2) := by
  have he := (readNumber_run n w s h hd.1 hd.2.1 hd.2.2).seq
    (emitLabel_run _ n (State.set_here ..)).within
  simp (disch := decide) only [State.set_set,State.set_other] at he
  rw [State.set_eq _ (show (s.set 0 w).reg 3 = [] from hd.2.1)] at he
  exact he.mono (by nlinarith)

def readEntry := Program.seq dropTwo (.seq readLabel (dropPrefix 10))

theorem readEntry_run (s : State) (n : ℕ) (w : Bits)
    (h : s.reg 0 = true :: false :: (numeral n ++ (ones 10 ++ w))) (hd : clearDigits s) :
    RunsTo readEntry s (((s.set 0 w).set 5 (true :: s.reg 5)).set 6
      (Codec.nat.put (n+1) ++ s.reg 6)) (80*(n+1)^2) := by
  have he := (dropTwo_run _ _ _ s h).within.seq
    ((readLabel_run _ n _ (State.set_here ..) (show clearDigits _ from hd)).seq
      (dropPrefix_run 10 w _ (by simp)).within)
  simp (disch := decide) only [set_order,State.set_set,State.set_other] at he
  exact he.mono (by have : 0 < (n+1)^2 := by positivity
                    omega)

end GI.RAM.Window
