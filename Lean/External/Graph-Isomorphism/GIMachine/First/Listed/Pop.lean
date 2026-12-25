module

public import GIMachine.First.Listed.Packer
public import GIMachine.First.Listed.Segment

@[expose] public section

/-!
# Restoring a framed cell in front of the accumulator

The two temporary registers are empty at both boundaries. The cost
does not involve the length of the untouched suffix or accumulator.
-/

namespace GI.RAM.First.Listed

def active (deg : ℕ) (s : State) (xs z : Bits) :=
  (s.set (31+deg) xs).set 0 z

def pop (deg : ℕ) :=
  Program.seq (Driver.restore 1 (31+deg) 2) (.seq (transfer 1 2) (transfer 2 0))

theorem pop_run (deg : ℕ) (s : State) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (x xs z : Bits) :
    RunsTo (pop deg) (active deg s (Driver.frame x ++ xs) z) (active deg s xs (x ++ z))
      (26*x.length+11) := by
  have er := Driver.restore_exec (active deg s (Driver.frame x ++ xs) z)
    (show 1 ≠ 31+deg by omega) (show 1 ≠ 2 by decide) (by omega)
    x xs (by simp (disch := omega) only [active,State.set_other,h₁])
    (by simp (disch := omega) only [active,State.set_other,h₂])
    (by simp (disch := omega) only [active,State.set_other,State.set_here])
  simp only [active,State.swap_set _ (show 1 ≠ 31+deg by omega),
    State.swap_set _ (show 0 ≠ 31+deg by omega),State.set_set] at er
  let u := active deg s xs z
  have u₁ : u.reg 1 = [] := by simp (disch := omega) only [u,active,State.set_other,h₁]
  have u₂ : u.reg 2 = [] := by simp (disch := omega) only [u,active,State.set_other,h₂]
  have a := transfer_exec (u.set 1 x) (show 1 ≠ 2 by decide) x rfl
  rw [State.set_set,State.set_eq _ u₁,State.set_other _ (show 2 ≠ 1 by decide),u₂,List.append_nil] at a
  have b := transfer_exec (u.set 2 x.reverse) (show 2 ≠ 0 by decide) x.reverse rfl
  rw [State.set_set,State.set_eq _ u₂,State.set_other _ (show 0 ≠ 2 by decide),
    List.reverse_reverse,List.length_reverse] at b
  have h := er.seq (a.seq b)
  simp only [u,active,State.set_here,State.set_set] at h
  exact h.within.mono (by omega)

theorem frame_test (x tail : Bits) : (Driver.frame x ++ tail).isEmpty = false := by
  have he : (Driver.frame x ++ tail) ≠ [] := by
    intro h
    have t := congrArg List.length h
    rw [List.length_append,Driver.frame_length,List.length_nil] at t
    omega
  exact List.isEmpty_eq_false_iff.mpr he

end GI.RAM.First.Listed
