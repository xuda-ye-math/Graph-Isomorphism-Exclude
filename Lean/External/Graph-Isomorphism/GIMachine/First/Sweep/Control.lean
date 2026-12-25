module

public import GIMachine.First.Sweep.Step

@[expose] public section

/-!
# Loop counters and restoration of the table registers
-/

namespace GI.RAM.First.Sweep

variable (deg : ℕ)

def advance := Program.seq (.op (.push (31+deg) true)) (.op (.pop (32+deg)))

theorem advance_run (i n : ℕ) (s : State) (hi : s.reg (31+deg) = ones i)
    (hn : s.reg (32+deg) = ones (n+1)) :
    RunsTo (advance deg) s ((s.set (31+deg) (ones (i+1))).set (32+deg) (ones n)) 3 := by
  have hr := (Executes.op s (.push (31+deg) true)).seq (Executes.op _ (.pop (32+deg)))
  rw [ones_succ] at hn ⊢
  simp (disch := omega) only [Op.apply,Op.cost,hi,State.set_other,hn,List.tail_cons] at hr
  exact hr.within

def tidy := Program.seq (clear (31+deg)) (clear (30+deg))

theorem tidy_run (n : ℕ) (b z : Bits) (s : State)
    (ht : s.reg (30+deg) = []) (hi : s.reg (31+deg) = []) :
    RunsTo (tidy deg) (((s.set (30+deg) b).set (31+deg) (ones n)).set 0 z)
      (s.set 0 z) (2*n+2*b.length+3) := by
  have hr := (clear_exec (((s.set (30+deg) b).set (31+deg) (ones n)).set 0 z) (31+deg)
    (ones n) (by simp (disch := omega) only [State.set_other,State.set_here])).seq
    (clear_exec _ (30+deg) b (by simp (disch := omega) only [State.set_other,State.set_here]))
  rw [State.swap_set _ (show 0 ≠ 31+deg by omega),State.set_set,
    State.set_eq _ (show (s.set (30+deg) b).reg (31+deg) = [] by
      rw [State.set_other _ (by omega),hi]),State.swap_set _ (show 0 ≠ 30+deg by omega),
    State.set_set,State.set_eq _ ht,ones_length] at hr
  exact hr.within.mono (by omega)

end GI.RAM.First.Sweep
