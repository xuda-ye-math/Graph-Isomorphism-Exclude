module

public import GIMachine.WindowInput.Pair.List

@[expose] public section

/-!
# Saving the two inverse shifts

Each representative is inverted once, immediately after its generator
list. The two inverse tables survive until both lists have been read.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def invert := Program.seq isolate (.seq writeInverse (clear 13))

theorem invert_run (p : Table n) (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (he : emptyTable s) :
    RunsTo invert s ((s.set 0 w).set 1 ((Codec.permutation n).put p⁻¹ ++ s.reg 1))
      (200*(n+1)^4) := by
  obtain ⟨h₂,lo,h₇,hi,h₁₂,h₁₃⟩ := he
  have hr := (isolate_run p w s h h₂ lo.2.1 h₇ h₁₂ h₁₃).seq
    ((writeInverse_run p (((s.set 0 w).set 7 (ones n)).set 13 ((Codec.permutation n).put p))
      (State.set_here ..) (by simp) (by simp [h₂]) lo hi).seq
      (clear_exec _ 13 ((Codec.permutation n).put p) (by simp)).within)
  simp (disch := decide) only [State.set_other,State.swap_set _ (show 1 ≠ 13 by decide),
    State.swap_set _ (show 13 ≠ 7 by decide),State.set_set] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 7 = [] from h₇),
    State.set_eq _ (show (s.set 0 w).reg 13 = [] from h₁₃)] at hr
  refine hr.mono ?_
  have hb := table_length p
  ring_nf at hb ⊢
  omega

def save (i : ℕ) := Program.seq (transfer 1 12) (transfer 12 i)

theorem save_run (i : ℕ) (hi : 12 < i) (s : State) (xs : Bits)
    (h : s.reg 1 = xs) (h₁₂ : s.reg 12 = []) (he : s.reg i = []) :
    RunsTo (save i) s ((s.set 1 []).set i xs) (10*xs.length+3) := by
  have ht := transfer_exec s (show 1 ≠ 12 by decide) xs h
  rw [h₁₂,List.append_nil] at ht
  have hr := ht.seq (transfer_exec _ hi.ne xs.reverse (State.set_here ..))
  rw [State.set_set,State.set_eq _ (show (s.set 1 []).reg 12 = [] from h₁₂),
    State.set_other _ hi.ne',State.set_other _ (show i ≠ 1 by omega),he,List.append_nil,
    List.reverse_reverse,List.length_reverse] at hr
  exact hr.within.mono (by omega)

def keepShift (i : ℕ) := Program.seq invert (save i)

theorem keepShift_run (i : ℕ) (hi : 12 < i) (p : Table n) (s : State) (w : Bits)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (he : emptyTable s)
    (h₁ : s.reg 1 = []) (hx : s.reg i = []) :
    RunsTo (keepShift i) s ((s.set 0 w).set i ((Codec.permutation n).put p⁻¹))
      (215*(n+1)^4) := by
  have ht := invert_run p s w h he
  rw [h₁,List.append_nil] at ht
  have hr := ht.seq (save_run i hi _ _ (State.set_here ..) (by simp [he.2.2.2.2.1])
    (by simp [show i ≠ 0 by omega, show i ≠ 1 by omega, hx]))
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 1 = [] from h₁)] at hr
  refine hr.mono ?_
  have hb := table_length p⁻¹
  ring_nf at hb ⊢
  omega

end GI.RAM.WindowInput.Pair
