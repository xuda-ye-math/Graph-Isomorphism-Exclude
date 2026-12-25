module

public import GIMachine.First.Listed.Pop

@[expose] public section

/-!
# The outer loop frame for a list of alternatives

The three private registers hold the current conjunction, the remaining
stack of alternatives and the reverse of the results produced so far.
The original numbered table is in the immediately preceding register.
-/

namespace GI.RAM.First.Listed

def bank (deg : ℕ) (s : State) (xs ys : Bits) :=
  (s.set (32+deg) xs).set (33+deg) ys.reverse

def fetch (deg : ℕ) := Driver.restore (31+deg) (32+deg) 1

def store (deg : ℕ) := transfer 0 (33+deg)

theorem fetch_run (deg : ℕ) (s : State) (h₁ : s.reg 1 = []) (ha : s.reg (31+deg) = [])
    (x xs ys : Bits) :
    RunsTo (fetch deg) (bank deg s (Driver.frame x ++ xs) ys)
      ((bank deg s xs ys).set (31+deg) x) (16*x.length+7) := by
  have ht := Driver.restore_exec (bank deg s (Driver.frame x ++ xs) ys)
    (show 31+deg ≠ 32+deg by omega) (show 31+deg ≠ 1 by omega) (by omega) x xs
    (by simp (disch := omega) only [bank,State.set_other,ha])
    (by simp (disch := omega) only [bank,State.set_other,h₁])
    (by simp (disch := omega) only [bank,State.set_other,State.set_here])
  rw [State.swap_set _ (show 31+deg ≠ 32+deg by omega),bank,
    State.swap_set _ (show 33+deg ≠ 32+deg by omega),State.set_set] at ht
  exact ht.within

theorem store_run (deg : ℕ) (s : State) (h₀ : s.reg 0 = []) (xs ys z : Bits) :
    RunsTo (store deg) ((bank deg s xs ys).set 0 z) (bank deg s xs (ys ++ z))
      (5*z.length+1) := by
  have ht := transfer_exec ((bank deg s xs ys).set 0 z) (show 0 ≠ 33+deg by omega) z rfl
  rw [State.set_set,State.set_eq _ (show (bank deg s xs ys).reg 0 = [] by
    simp (disch := omega) only [bank,State.set_other,h₀]),
    State.set_other _ (show 33+deg ≠ 0 by omega),bank,State.set_here,State.set_set] at ht
  rw [bank,bank,List.reverse_append]
  exact ht.within

theorem bank_test (deg : ℕ) (s : State) (x xs ys : Bits) :
    Test.eval (bank deg s (Driver.frame x ++ xs) ys) (.nonempty (32+deg)) = true := by
  simp (disch := omega) only [Test.eval,bank,State.set_other,State.set_here,frame_test]
  rfl

end GI.RAM.First.Listed
