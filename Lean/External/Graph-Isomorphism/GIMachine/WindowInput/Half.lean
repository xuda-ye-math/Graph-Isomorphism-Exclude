module

public import GIMachine.Window.Digits

@[expose] public section

/-!
# Unary division by two

Register three is consumed. Each complete pair pushes one count bit to
register four. A final unpaired bit goes to register five.
-/

namespace GI.RAM.WindowInput

open Window

def pairStep : Program :=
  .seq (.op (.pop 3)) (.branch (.nonempty 3)
    (.seq (.op (.pop 3)) (.op (.push 4 true))) (.op (.push 5 true)))

def separate := Program.loop (.nonempty 3) pairStep

theorem pair_more (s : State) (n : ℕ) (h : s.reg 3 = ones (n+2)) :
    Executes pairStep s ((s.set 3 (ones n)).set 4 (true::s.reg 4)) 6 := by
  refine (Executes.op s (.pop 3)).seq (Executes.choose_yes (n := 3) ?_ ?_)
  · simp [Test.eval, Op.apply, h, ones_succ]
  · have he := (Executes.op ((Op.pop 3).apply s) (.pop 3)).seq
      (Executes.op _ (.push 4 true))
    simpa only [Op.cost, Op.apply, State.set_here, State.set_set,
      State.set_other _ (show 4 ≠ 3 by decide), h, ones_succ, List.tail_cons] using he

theorem pair_last (s : State) (h : s.reg 3 = ones 1) :
    Executes pairStep s ((s.set 3 []).set 5 (true::s.reg 5)) 4 := by
  refine (Executes.op s (.pop 3)).seq (Executes.choose_no (n := 1) ?_ ?_)
  · simp [Test.eval, Op.apply, h, ones_succ]
  · simpa [Op.cost, Op.apply, h, ones_succ] using
      Executes.op ((Op.pop 3).apply s) (.push 5 true)

theorem separate_run (n : ℕ) (s : State) (h : s.reg 3 = ones n) :
    RunsTo separate s (((s.set 3 []).set 4 (ones (n/2) ++ s.reg 4)).set 5
      (ones (n%2) ++ s.reg 5)) (6*n+1) := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    rw [ones_zero] at h
    simp only [State.set_eq _ h, Nat.zero_div, Nat.zero_mod, ones_zero, List.nil_append,
      State.set_id, Nat.mul_zero, Nat.zero_add]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | one =>
    have he := RunsTo.loop_step (b := .nonempty 3) (by simp [Test.eval,h,ones_succ])
      (pair_last s h).within ((Executes.loop_stop (by simp [Test.eval])).within)
    rw [show 1 / 2 = 0 by decide, ones_zero, List.nil_append,
      State.set_eq _ (show (s.set 3 []).reg 4 = s.reg 4 from rfl)]
    exact he.mono (by decide)
  | more n ih _ =>
    have he := RunsTo.loop_step (b := .nonempty 3) (by simp [Test.eval,h,ones_succ])
      (pair_more s n h).within (ih _ (by simp))
    simp (disch := decide) only [set_order, State.set_set, State.set_here, State.set_other,
      ones_append_true] at he
    rw [show (n+2)/2 = n/2+1 by omega, show (n+2)%2 = n%2 by omega]
    exact he.mono (by omega)

end GI.RAM.WindowInput
