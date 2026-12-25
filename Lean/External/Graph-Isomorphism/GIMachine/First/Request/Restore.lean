module

public import GIMachine.First.Request.Prepare

@[expose] public section

/-!
# Clearing the persistent registers and attaching the original header
-/

namespace GI.RAM.First.Request

open Window

variable {p x : ℕ}

def discard := Program.seq (clear 28) (.seq (clear 27) (.seq (clear 26) (clear 25)))

theorem discard_run (a b c d : Bits) (s : State)
    (hs : ∀ i, 25 ≤ i → i ≤ 28 → s.reg i = []) :
    RunsTo discard ((((s.set 25 a).set 26 b).set 27 c).set 28 d) s
      (2*a.length+2*b.length+2*c.length+2*d.length+7) := by
  have h₂₅ := clear_exec (s.set 25 a) 25 a (State.set_here ..)
  rw [State.set_set,State.set_eq _ (hs 25 (by decide) (by decide))] at h₂₅
  have h₂₆ := clear_exec ((s.set 25 a).set 26 b) 26 b (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 25 a).reg 26 = [] from hs 26 (by decide) (by decide))] at h₂₆
  have h₂₇ := clear_exec (((s.set 25 a).set 26 b).set 27 c) 27 c (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show ((s.set 25 a).set 26 b).reg 27 = [] from
    hs 27 (by decide) (by decide))] at h₂₇
  have h₂₈ := clear_exec ((((s.set 25 a).set 26 b).set 27 c).set 28 d) 28 d (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (((s.set 25 a).set 26 b).set 27 c).reg 28 = [] from
    hs 28 (by decide) (by decide))] at h₂₈
  exact (h₂₈.seq (h₂₇.seq (h₂₆.seq h₂₅))).within.mono (by omega)

def move := Program.seq (transfer 1 29) (transfer 29 0)

theorem move_run (s : State) (b : Bits) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (h₂₉ : s.reg 29 = []) :
    RunsTo move (s.set 1 b) (s.set 0 b) (10*b.length+3) := by
  have h := (transfer_exec (s.set 1 b) (show 1 ≠ 29 by decide) b (State.set_here ..)).seq
    (transfer_exec _ (show 29 ≠ 0 by decide) b.reverse (by simp [h₂₉]))
  simp (disch := decide) only [State.set_other,State.set_set,h₀,h₂₉,List.append_nil,
    List.reverse_reverse,List.length_reverse,State.set_eq _ h₁,State.set_eq _ h₂₉] at h
  exact h.within.mono (by omega)

def finish := Program.seq (.seq (transfer 29 1) move) discard

theorem attach_run (s : State) (H M : Bits) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (h₂₉ : s.reg 29 = []) :
    RunsTo (.seq (transfer 29 1) move) ((s.set 29 H.reverse).set 1 M) (s.set 0 (H ++ M))
      (5*H.length+10*(H ++ M).length+5) := by
  have ht := transfer_exec ((s.set 29 H.reverse).set 1 M) (show 29 ≠ 1 by decide)
    H.reverse (by simp)
  simp (disch := decide) only [State.set_here,State.set_set,List.reverse_reverse,
    State.swap_set _ (show 1 ≠ 29 by decide),State.set_eq _ h₂₉,List.length_reverse] at ht
  exact (ht.within.seq (move_run s (H ++ M) h₀ h₁ h₂₉)).mono (by omega)

def finishCost (p x m a b z : ℕ) := 2*x+2*p+200*(p+x+1)^2*(m+1)+2*b+5*a+10*z+13

theorem finish_run (ps : List (Window.Table p × Window.Table x)) (col : Fin x → ℕ)
    (s : State) (he : low s) (M : Bits) :
    RunsTo finish ((prepared ps col s).set 1 M) (s.set 0 (header ps ++ M))
      (finishCost p x ps.length (header ps).length (vector col).length (header ps ++ M).length) := by
  let u := (fixed ps s).set 28 (vector col)
  have ha := attach_run u (header ps) M (he 0 (by decide)) (he 1 (by decide)) (he 29 (by decide))
  have hr := discard_run (ones x) (ones p) (args ps) (vector col) (s.set 0 (header ps ++ M))
    (by intro i hi hi'; rw [State.set_other _ (show i ≠ 0 by omega)]; exact he _ (by omega))
  unfold u fixed at ha
  rw [State.swap_set _ (show 28 ≠ 0 by decide),State.swap_set _ (show 27 ≠ 0 by decide),
    State.swap_set _ (show 26 ≠ 0 by decide),State.swap_set _ (show 25 ≠ 0 by decide)] at ha
  refine (ha.seq hr).mono ?_
  rw [ones_length,ones_length,finishCost,Nat.mul_assoc 200]
  have hh := args_length ps
  rw [Nat.mul_assoc 100] at hh
  omega

end GI.RAM.First.Request
