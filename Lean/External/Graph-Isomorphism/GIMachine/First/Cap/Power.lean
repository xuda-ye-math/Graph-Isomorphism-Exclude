module

public import GIMachine.Window.Accumulate
public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# An uncapped binary power with output-sensitive time

The binary string of i ones is evaluated starting at zero. Incrementing
the result gives exactly the power of two. The following record need
not be copied during the expansion.
-/

namespace GI.RAM.First.Cap

open Window

theorem score_ones (i n : ℕ) : score (ones i) n + 1 = 2^i * (n+1) := by
  induction i generalizing n with
  | zero => simp [score]
  | succ i ih =>
    rw [ones_succ,score_step,ih,Bool.toNat_true,Nat.pow_succ]
    ring

def power := Program.seq (.seq (readUnary 0 2)
  (.seq evaluate (.op (.push 3 true)))) (prependUnary 3 0)

theorem power_run (i : ℕ) (tail : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put i ++ tail) (h₂ : s.reg 2 = [])
    (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo power s (s.set 0 (Codec.nat.put (2^i) ++ tail)) (32*(2^i+1)^2) := by
  have a := readUnary_exec s (show 0 ≠ 2 by decide) i tail h
  rw [h₂,List.append_nil] at a
  have b := evaluate_run (ones i) ((s.set 0 tail).set 2 (ones i)) 0
    (State.set_here ..) h₃ h₄
  have c := a.within.seq (b.seq (Executes.op _ (.push 3 true)).within)
  simp only [Op.apply,Op.cost,State.set_here,State.set_set,
    State.set_eq _ (show (s.set 0 tail).reg 2 = [] from h₂),ones_length] at c
  have he : score (ones i) 0 + 1 = 2^i := by simpa using score_ones i 0
  rw [← ones_succ,he] at c
  have d := c.seq (prependUnary_exec _ (show 3 ≠ 0 by decide) (2^i) (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ (show (s.set 0 tail).reg 3 = [] from h₃),
    State.set_other _ (show 0 ≠ 3 by decide),State.set_here,State.set_set] at d
  refine d.mono ?_
  have hlt := Nat.lt_two_pow_self (n := i)
  nlinarith

end GI.RAM.First.Cap
