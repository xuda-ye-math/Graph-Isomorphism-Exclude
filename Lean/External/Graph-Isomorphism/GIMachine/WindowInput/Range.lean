module

public import GIMachine.WindowInput.Entries

@[expose] public section

/-!
# Serializing the full list of positions

The countdown register holds the number of positions still to be
inserted. Decrementing it gives the next value, including zero.
-/

namespace GI.RAM.WindowInput

open Window

def rangeStep := Program.seq (.seq (.op (.pop 2)) (copy 2 3 4))
  (.seq (writeNumber 1) (consTag 1))

theorem rangeStep_run (n : ℕ) (s : State) (h : s.reg 2 = ones (n+1)) (hd : emptyDigits s) :
    RunsTo rangeStep s ((s.set 2 (ones n)).set 1 (cell numeral n ++ s.reg 1)) (90*(n+1)^2) := by
  have hc := (Executes.op s (.pop 2)).seq
    (copy_exec _ (show 2 ≠ 3 by decide) (show 2 ≠ 4 by decide) (by decide)
      (by simp [Op.apply,hd.2.1]))
  simp (disch := decide) only [Op.cost,Op.apply,h,ones_succ,List.tail_cons,State.set_here,
    State.set_other,hd.1,List.append_nil,ones_length] at hc
  have he := hc.within.seq
    ((writeNumber_run 1 (by decide) n ((s.set 2 (ones n)).set 3 (ones n)) (State.set_here ..)
      hd.2.1 hd.2.2.1 hd.2.2.2 (by decide)).seq (consTag_run 1 _))
  simp (disch := decide) only [State.set_here,State.set_other,State.set_set] at he
  rw [State.set_eq _ (show (s.set 2 (ones n)).reg 3 = [] from hd.1)] at he
  rw [cell,List.append_assoc]
  exact he.mono (by nlinarith)

def rangeLoop := Program.loop (.nonempty 2) rangeStep

theorem rangeLoop_run (n : ℕ) (s : State) (h : s.reg 2 = ones n) (hd : emptyDigits s) :
    RunsTo rangeLoop s ((s.set 2 []).set 1 (stream numeral (List.range n) ++ s.reg 1))
      (91*(n+1)^2*n+1) := by
  induction n generalizing s with
  | zero =>
    rw [ones_zero] at h
    rw [s.set_eq h,List.range_zero,stream_nil,List.nil_append,State.set_id,Nat.mul_zero]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | succ n ih =>
    have he := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,h,ones_succ])
      (rangeStep_run n s h hd) (ih _ (by simp) hd)
    simp only [State.swap_set _ (show 1 ≠ 2 by decide),State.set_set,State.set_here] at he
    rw [List.range_succ,stream_append,stream_single,List.append_assoc]
    refine he.mono ?_
    ring_nf
    omega

end GI.RAM.WindowInput
