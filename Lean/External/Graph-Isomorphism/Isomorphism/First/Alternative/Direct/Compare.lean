module

public import Isomorphism.First.Alternative.Direct.Header
public import GIMachine.WindowInput.Pair.Multiply
public import GIMachine.Encoding.Compare

@[expose] public section

/-!
# A polynomial comparison with the large degree threshold

Register zero holds the packet. Register 26 holds the internal degree.
Only the two logarithms and the square of the second are materialized.
The comparison consumes both temporary fields and restores the state
before running either continuation.
-/

namespace GI.RAM.WindowGuard

open Window

def parameter : Program :=
  .seq (logSize 26) (.seq WindowInput.Pair.squareSize (clear 25))

def argument : Program :=
  .seq (logSize 0) (transfer 25 2)

theorem parameter_run (d : ℕ) (s : State) (hd : s.reg 26 = Codec.nat.put d)
    (h₁ : s.reg 1 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = [])
    (ho : s.reg 25 = []) :
    RunsTo parameter s (s.set 1 (Codec.nat.put ((Scales.mk d).r^2))) (100*(d+2)^2) := by
  let r := Nat.clog 2 (d+2)
  have hl := logSize_run 26 d [] s (by decide) (by decide) (by decide)
    (by rw [hd, List.append_nil]) h₃ h₄ h₅ ho
  have hm := WindowInput.Pair.squareSize_run r (s.set 25 (ones r)) (State.set_here ..) h₃ h₄ h₅
  rw [State.set_other _ (show 1 ≠ 25 by decide), h₁, List.append_nil] at hm
  have he := hl.seq (hm.seq (clear_exec _ 25 (ones r) (by simp)).within)
  rw [State.swap_set _ (show 1 ≠ 25 by decide), State.set_set, State.set_eq _ ho,
    ones_length] at he
  rw [sq (Scales.mk d).r]
  refine he.mono ?_
  have hr : r ≤ d+1 := logSize_le d
  have hq := Nat.pow_le_pow_left (Nat.add_le_add_right hr 1) 2
  nlinarith

theorem argument_run (n : ℕ) (w : Bits) (s : State) (hn : s.reg 0 = Codec.nat.put n ++ w)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = [])
    (ho : s.reg 25 = []) :
    RunsTo argument s (s.set 2 (ones (Nat.clog 2 (n+2)))) (64*n + 60) := by
  have hl := logSize_run 0 n w s (by decide) (by decide) (by decide) hn h₃ h₄ h₅ ho
  have he := hl.seq (transfer_exec _ (show 25 ≠ 2 by decide) _ (State.set_here ..)).within
  rw [State.set_set, State.set_eq _ ho, State.set_other _ (show 2 ≠ 25 by decide),
    h₂, List.append_nil, ones_reverse, ones_length] at he
  exact he.mono (by have := logSize_le n; omega)

def compare (yes no : Program) : Program :=
  .seq (cancel 2 1) (.branch (.nonempty 1) (.seq (clear 1) yes) no)

theorem compare_run (x y : ℕ) {yes no : Program} (s t : State) {m : ℕ}
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (exec : RunsTo (if x ≤ y then yes else no) s t m) :
    RunsTo (compare yes no) ((s.set 2 (ones x)).set 1 (Codec.nat.put y))
      t (4*x + 2*y + 7 + m) := by
  let w := (Codec.nat.put y).drop x
  have hc := cancel_exec ((s.set 2 (ones x)).set 1 (Codec.nat.put y))
    (show 2 ≠ 1 by decide) x (by simp)
  rw [State.set_here, State.swap_set _ (show 1 ≠ 2 by decide), State.set_set,
    State.set_set, State.set_eq _ h₂] at hc
  have hw : w.length = y+1-x := by simp only [w, List.length_drop, Codec.nat_length]
  by_cases h : x ≤ y
  · rw [ite_eq_left h] at exec
    have clear := (clear_exec (s.set 1 w) 1 w (State.set_here ..)).within
    rw [State.set_set, State.set_eq _ h₁, hw] at clear
    have ht : Test.eval (s.set 1 w) (.nonempty 1) = true := by
      have hw' : w ≠ [] := fun he => by rw [he, List.length_nil] at hw; omega
      simp [Test.eval, hw']
    exact (hc.within.seq (RunsTo.choose_yes ht (clear.seq exec))).mono (by omega)
  · rw [ite_eq_right h] at exec
    have hw' : (Codec.nat.put y).drop x = [] :=
      List.drop_eq_nil_of_le (by rw [Codec.nat_length]; omega)
    rw [hw', State.set_eq _ h₁] at hc
    have ht : Test.eval s (.nonempty 1) = false := by simp [Test.eval, h₁]
    exact (hc.within.seq (RunsTo.choose_no ht exec)).mono (by omega)

end GI.RAM.WindowGuard
