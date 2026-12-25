module

public import GIMachine.WindowInput.Half
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Computing a rounded binary logarithm in unary

The counter starts at one less than the desired argument. The number
of nonzero counters visited by repeated floor division by two is the
ceiling logarithm. The cost of all divisions together is linear.
-/

namespace GI.RAM.WindowGuard

open Window

def halve : Program :=
  .seq WindowInput.separate (.seq (transfer 4 3)
    (.seq (.op (.pop 5)) (.op (.push 25 true))))

theorem halve_run (n : ℕ) (s : State) (h : s.reg 3 = ones n)
    (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo halve s ((s.set 3 (ones (n/2))).set 25 (true :: s.reg 25)) (9*n + 8) := by
  have hs := WindowInput.separate_run n s h
  rw [h₄, h₅, List.append_nil, List.append_nil] at hs
  have he := hs.seq ((transfer_exec _ (show 4 ≠ 3 by decide) (ones (n/2)) (by simp)).within.seq
    (((Executes.op _ (.pop 5)).seq (Executes.op _ (.push 25 true))).within))
  have ht : (ones (n%2)).tail = [] := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl
  simp (disch := decide) only [Op.cost, Op.apply, set_order, State.set_set, State.set_here,
    State.set_other, ones_length, ones_reverse, List.append_nil, ht] at he
  rw [State.set_eq _ (show (s.set 3 (ones (n/2))).reg 4 = [] from h₄),
    State.set_eq _ (show (s.set 3 (ones (n/2))).reg 5 = [] from h₅)] at he
  exact he.mono (by omega)

def logarithm : Program := .loop (.nonempty 3) halve

theorem logarithm_run (n : ℕ) (s : State) (h : s.reg 3 = ones n)
    (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo logarithm s ((s.set 3 []).set 25 (ones (Nat.clog 2 (n+1)) ++ s.reg 25))
      (36*n + 1) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [ones_zero] at h
      simp only [Nat.zero_add, Nat.clog_one_right, ones_zero, List.nil_append,
        s.set_eq h, State.set_id, Nat.mul_zero]
      exact (Executes.loop_stop (by simp [Test.eval, h])).within
    have ht : Test.eval s (.nonempty 3) = true := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [Test.eval, h, ones_succ]
    have he := RunsTo.loop_step ht (halve_run n s h h₄ h₅)
      (ih (n/2) (by omega) _ (by simp) h₄ h₅)
    simp (disch := decide) only [set_order, State.set_set, State.set_here, ones_append_true] at he
    rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ n+1),
      show (n+1+2-1)/2 = n/2+1 by omega]
    exact he.mono (by omega)

end GI.RAM.WindowGuard
