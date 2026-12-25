module

public import GITheory.Bound.Quartic.Scale
public import Isomorphism.First.Alternative.Candidate.Power

@[expose] public section

/-!
# Selecting the direct quartic branch on the bit machine

The packet starts with the unary degree in register zero. Register 26
contains the internal parameter. The machine compares the logarithm of
the degree plus two with the square of the parameter. It does not need
to construct the exponential threshold. The selected continuation sees
the entire original state, including the stack and random-access memory.
-/

namespace GI.RAM.QuarticGuard

open GI.Quartic

/-- Read register 26 without consuming it and write the terminated
unary square into register 1. -/
def parameter : Program :=
  .seq (WindowGuard.power 26 1) (prependUnary 3 1)

theorem parameter_run (d : ℕ) (s : State) (hd : s.reg 26 = Codec.nat.put d)
    (h₁ : s.reg 1 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = [])
    (ho : s.reg 25 = []) :
    RunsTo parameter s (s.set 1 (Codec.nat.put (d^2))) (74*(d+1)^2) := by
  have hp := WindowGuard.power_run 26 1 d [] s (by decide) (by decide) (by decide)
    (by rw [hd,List.append_nil]) h₃ h₄ h₅ ho
  have he := hp.seq (prependUnary_exec _ (show 3 ≠ 1 by decide) _ (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ h₃,State.set_other _ (show 1 ≠ 3 by decide),
    h₁,List.append_nil] at he
  have hm := Nat.pow_le_pow_left (show d ≤ d+1 by omega) 2
  have hn : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  exact he.mono (by norm_num; omega)

/-- The guard uses a non-strict comparison, so equality goes to `yes`. -/
def select (yes no : Program) : Program :=
  .seq WindowGuard.argument (.seq parameter (WindowGuard.compare yes no))

theorem threshold (n d : ℕ) :
    Nat.clog 2 (n+2) ≤ d^2 ↔ n+2 ≤ requestScale d :=
  Nat.clog_le_iff_le_pow (by decide)

theorem arithmetic (n d : ℕ) :
    1 + (64*n + 60) + (1 + 74*(d+1)^2 + (4*Nat.clog 2 (n+2) + 2*d^2 + 7)) ≤
      200*(n+2+d)^2 := by
  have hn := WindowGuard.logSize_le n
  nlinarith [Nat.zero_le (n*d)]

/-- Only the six temporary registers used by the guard need to be empty. -/
theorem select_run_of_clean (n d : ℕ) (w : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : s.reg 0 = Codec.nat.put n ++ w) (hd : s.reg 26 = Codec.nat.put d)
    (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = [])
    (h₅ : s.reg 5 = []) (ho : s.reg 25 = [])
    (exec : RunsTo (if n+2 ≤ requestScale d then yes else no) s t m) :
    RunsTo (select yes no) s t (200*(n+2+d)^2 + m) := by
  have ha := WindowGuard.argument_run n w s hn h₂ h₃ h₄ h₅ ho
  have hp := parameter_run d (s.set 2 (ones (Nat.clog 2 (n+2)))) hd h₁ h₃ h₄ h₅ ho
  have hc := WindowGuard.compare_run (Nat.clog 2 (n+2)) (d^2)
    (yes := yes) (no := no) s t (m := m) h₁ h₂ (by simpa only [threshold] using exec)
  exact (ha.seq (hp.seq hc)).mono (by have := arithmetic n d; omega)

/-- Entry contract for the standard scratch interval of the stack driver. -/
theorem select_run (n d : ℕ) (w : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : s.reg 0 = Codec.nat.put n ++ w) (hd : s.reg 26 = Codec.nat.put d)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if n+2 ≤ requestScale d then yes else no) s t m) :
    RunsTo (select yes no) s t (200*(n+2+d)^2 + m) :=
  select_run_of_clean n d w hn hd (hs 1 (by decide) (by decide))
    (hs 2 (by decide) (by decide)) (hs 3 (by decide) (by decide))
    (hs 4 (by decide) (by decide)) (hs 5 (by decide) (by decide))
    (hs 25 (by decide) (by decide)) exec

end GI.RAM.QuarticGuard
