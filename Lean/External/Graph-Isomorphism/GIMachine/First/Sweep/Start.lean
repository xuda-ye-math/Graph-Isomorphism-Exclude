module

public import GIMachine.Encoding.Skip
public import GIMachine.Bounded

@[expose] public section

/-!
# Preparing the forward orbit sweep

Register 30 plus the frame size holds the original table. The following
three registers hold the current zero-based index, the number of rows
remaining and a temporary copy of the accumulator.
-/

namespace GI.RAM.First.Sweep

variable (deg : ℕ)

def count := Program.seq (skipUnary 1) (.seq (readUnary 1 (32+deg)) (clear 1))

theorem count_run (p x : ℕ) (w : Bits) (s : State)
    (h : s.reg 1 = Codec.nat.put p ++ (Codec.nat.put x ++ w))
    (he : s.reg (32+deg) = []) :
    RunsTo (count deg) s ((s.set 1 []).set (32+deg) (ones x))
      (2*p+4*x+2*w.length+9) := by
  have hs := skipUnary_exec s p _ h
  have hr := hs.seq ((readUnary_exec _ (show 1 ≠ 32+deg by omega) x w (State.set_here ..)).seq
    (clear_exec _ 1 w (by simp [show 1 ≠ 32+deg by omega])))
  simp (disch := omega) only [State.set_other,State.set_set,he,List.append_nil] at hr
  rw [State.swap_set _ (show 32+deg ≠ 1 by omega),State.set_set] at hr
  exact hr.within.mono (by omega)

def start := Program.seq (copy 0 (30+deg) 1) (.seq (copy 0 1 2) (count deg))

theorem start_run (p x : ℕ) (w : Bits) (s : State)
    (h : s.reg 0 = Codec.nat.put p ++ (Codec.nat.put x ++ w))
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (ht : s.reg (30+deg) = [])
    (hn : s.reg (32+deg) = []) :
    RunsTo (start deg) s ((s.set (30+deg) (s.reg 0)).set (32+deg) (ones x))
      (30*(s.reg 0).length+17) := by
  have hc := copy_exec s (show 0 ≠ 30+deg by omega) (show 0 ≠ 1 by decide)
    (by omega) h₁
  rw [ht,List.append_nil] at hc
  have hd := copy_exec (s.set (30+deg) (s.reg 0)) (show 0 ≠ 1 by decide)
    (show 0 ≠ 2 by decide) (by decide) (by rw [State.set_other _ (by omega),h₂])
  rw [State.set_other _ (show 0 ≠ 30+deg by omega),State.set_other _ (show 1 ≠ 30+deg by omega),
    h₁,List.append_nil] at hd
  have hr := hc.within.seq (hd.within.seq
    (count_run deg p x w _ ((State.set_here ..).trans h)
      (by simp (disch := omega) only [State.set_other,hn])))
  rw [State.set_set,State.set_eq _ (show (s.set (30+deg) (s.reg 0)).reg 1 = [] by
    rw [State.set_other _ (by omega),h₁])] at hr
  exact hr.mono (by rw [h,List.length_append,List.length_append,
    Codec.nat_length,Codec.nat_length]; omega)

end GI.RAM.First.Sweep
