module

public import GIMachine.Window.Digits

@[expose] public section

/-!
# Doubling a unary accumulator

The temporary stack is restored to empty and no bound on the initial
memory or on the other registers occurs in the cost.
-/

namespace GI.RAM.Window

def twiceStep := Program.seq (.op (.pop 4))
  (.seq (.op (.push 3 true)) (.op (.push 3 true)))

def twiceLoop := Program.loop (.nonempty 4) twiceStep

def twice := Program.seq (transfer 3 4) twiceLoop

theorem twice_step (s : State) (n : ℕ) (h : s.reg 4 = ones (n+1)) :
    Executes twiceStep s ((s.set 4 (ones n)).set 3 (true::true::s.reg 3)) 5 := by
  have he := (Executes.op s (.pop 4)).seq ((Executes.op _ (.push 3 true)).seq
    (Executes.op _ (.push 3 true)))
  simp only [Op.cost,Op.apply,h,ones_succ,List.tail_cons,State.set_here,State.set_set,
    State.set_other _ (show 3 ≠ 4 by decide)] at he
  exact he

theorem twice_loop (s : State) (n : ℕ) (h : s.reg 4 = ones n) :
    Executes twiceLoop s ((s.set 4 []).set 3 (ones (2*n) ++ s.reg 3)) (6*n+1) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.mul_zero,ones_zero,List.nil_append,State.set_eq _ (show s.reg 4 = [] from h),State.set_id]
    exact Executes.loop_stop (by simp [Test.eval,h])
  | succ n ih =>
    have he := Executes.loop_step (b := .nonempty 4) (by simp [Test.eval,h,ones_succ])
      (twice_step s n h) (ih _ (by simp))
    simp only [State.swap_set _ (show 3 ≠ 4 by decide),State.set_set,State.set_here] at he
    rw [Nat.mul_succ,ones_add,List.append_assoc,
      show 6*(n+1)+1 = 1+5+(6*n+1) by omega]
    exact he

theorem twice_run (s : State) (n : ℕ) (h : s.reg 3 = ones n) (hf : s.reg 4 = []) :
    Executes twice s (s.set 3 (ones (2*n))) (11*n+3) := by
  have he := (transfer_exec s (show 3 ≠ 4 by decide) (ones n) h).seq
    (twice_loop _ n (by simp [hf]))
  simp only [ones_length,State.set_set,State.set_other _ (show 3 ≠ 4 by decide),
    State.set_here,List.append_nil,State.swap_set _ (show 4 ≠ 3 by decide)] at he
  rw [State.set_eq _ (show (s.set 3 (ones (2*n))).reg 4 = [] from hf)] at he
  rw [show 11*n+3 = 1+(5*n+1)+(6*n+1) by omega]
  exact he

end GI.RAM.Window
