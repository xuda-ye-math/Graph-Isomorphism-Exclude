module

public import GIMachine.First.Sweep.Start

@[expose] public section

/-!
# Sending the row index and restoring the accumulator

The two components receive ordinary self-delimiting words on register
zero. Neither component is given access to a proof-dependent address.
-/

namespace GI.RAM.First.Sweep

variable (deg : ℕ)

def index := Program.seq (copy (31+deg) 1 2) (prependUnary 1 0)

theorem index_run (i : ℕ) (s : State) (hi : s.reg (31+deg) = ones i)
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) :
    RunsTo (index deg) s (s.set 0 (Codec.nat.put i ++ s.reg 0)) (18*i+7) := by
  have hs := copy_exec s (show 31+deg ≠ 1 by omega) (show 31+deg ≠ 2 by omega) (by decide) h₂
  rw [hi,ones_length,h₁,List.append_nil] at hs
  have hr := hs.seq (prependUnary_exec _ (show 1 ≠ 0 by decide) i (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₁,State.set_other _ (show 0 ≠ 1 by decide)] at hr
  exact hr.within.mono (by omega)

def send := Program.seq (transfer 0 (33+deg)) (.seq (copy (30+deg) 0 1) (index deg))

theorem send_run (i : ℕ) (acc b : Bits) (s : State) (h : s.reg 0 = acc)
    (ht : s.reg (30+deg) = b) (hi : s.reg (31+deg) = ones i) (hs : s.reg (33+deg) = [])
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) :
    RunsTo (send deg) s ((s.set (33+deg) acc.reverse).set 0 (Codec.nat.put i ++ b))
      (5*acc.length+13*b.length+18*i+13) := by
  have hp := transfer_exec s (show 0 ≠ 33+deg by omega) acc h
  rw [hs,List.append_nil] at hp
  let u := (s.set 0 []).set (33+deg) acc.reverse
  have hc := copy_exec u (show 30+deg ≠ 0 by omega) (show 30+deg ≠ 1 by omega)
    (by decide) (by simp (disch := omega) only [u,State.set_other,h₁])
  simp (disch := omega) only [u,State.set_here,State.set_other,ht,List.append_nil] at hc
  have hf := index_run deg i (u.set 0 b)
    (by simp (disch := omega) only [u,State.set_other,hi])
    (by simp (disch := omega) only [u,State.set_other,h₁])
    (by simp (disch := omega) only [u,State.set_other,h₂])
  have hr := hp.within.seq (hc.within.seq hf)
  unfold u at hr
  rw [State.set_here,State.set_set,State.swap_set _ (show 0 ≠ 33+deg by omega),State.set_set] at hr
  exact hr.mono (by omega)

theorem join_run (a z : Bits) (s : State) (hs : s.reg (33+deg) = []) :
    RunsTo (transfer (33+deg) 0) ((s.set (33+deg) a.reverse).set 0 z) (s.set 0 (a ++ z))
      (5*a.length+1) := by
  have hr := transfer_exec ((s.set (33+deg) a.reverse).set 0 z)
    (show 33+deg ≠ 0 by omega) a.reverse
    (by rw [State.set_other _ (by omega),State.set_here])
  rw [State.set_here,State.swap_set _ (show 0 ≠ 33+deg by omega),State.set_set,State.set_set,
    State.set_eq _ hs,List.reverse_reverse,List.length_reverse] at hr
  exact hr.within

end GI.RAM.First.Sweep
