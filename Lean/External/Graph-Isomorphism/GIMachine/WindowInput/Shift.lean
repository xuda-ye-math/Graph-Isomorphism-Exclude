module

public import GIMachine.WindowInput.List

@[expose] public section

/-!
# Inserting the degree and the shift

Register seventeen holds the degree throughout this phase. The two
tables of the shift precede its binary degree in the serialized record.
-/

namespace GI.RAM.WindowInput

open Window

def moveRow := Program.seq (transfer 14 16) (transfer 16 1)

theorem moveRow_run (s : State) (xs : Bits) (h : s.reg 14 = xs) (h₁₆ : s.reg 16 = []) :
    RunsTo moveRow s ((s.set 14 []).set 1 (xs ++ s.reg 1)) (10*xs.length+3) := by
  have ht := transfer_exec s (show 14 ≠ 16 by decide) xs h
  rw [h₁₆,List.append_nil] at ht
  have he := ht.seq (transfer_exec _ (show 16 ≠ 1 by decide) xs.reverse (State.set_here ..))
  simp (disch := decide) only [State.set_other,State.set_set,List.length_reverse,
    List.reverse_reverse] at he
  rw [State.set_eq _ (show (s.set 14 []).reg 16 = [] from h₁₆)] at he
  exact he.within.mono (by omega)

def encodeShift := Program.seq encodePerm moveRow

theorem encodeShift_run {n : ℕ} (p : Table n) (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (hd : emptyList s) :
    RunsTo encodeShift s ((s.set 0 w).set 1 (both p ++ s.reg 1)) (730*(n+1)^4) := by
  have hp := encodePerm_run p w s h hd.1
  rw [hd.2.1,List.append_nil] at hp
  have he := hp.seq (moveRow_run _ (both p) (State.set_here ..) (by simp [hd.2.2.2]))
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 14 = [] from hd.2.1),
    State.set_other _ (show 1 ≠ 14 by decide),State.set_other _ (show 1 ≠ 0 by decide)] at he
  refine he.mono ?_
  have hb := both_bound p
  ring_nf at hb ⊢
  omega

def insertDegree := Program.seq (copy 17 3 4) (writeNumber 1)

theorem insertDegree_run (n : ℕ) (s : State) (h : s.reg 17 = ones n) (hd : emptyDigits s) :
    RunsTo insertDegree s (s.set 1 (numeral n ++ s.reg 1)) (60*(n+1)^2) := by
  have hc := copy_exec s (show 17 ≠ 3 by decide) (show 17 ≠ 4 by decide) (by decide) hd.2.1
  rw [h,ones_length,hd.1,List.append_nil] at hc
  have he := hc.within.seq (writeNumber_run 1 (by decide) n _ (State.set_here ..)
    hd.2.1 hd.2.2.1 hd.2.2.2 (by decide))
  rw [State.set_set,State.set_eq _ hd.1,State.set_other _ (show 1 ≠ 3 by decide)] at he
  exact he.mono (by nlinarith)

end GI.RAM.WindowInput
