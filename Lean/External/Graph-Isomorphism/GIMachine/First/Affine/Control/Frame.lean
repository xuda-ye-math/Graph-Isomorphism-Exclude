module

public import GIMachine.First.Listed.Pop

@[expose] public section

/-!
# Suspending a lower chief step during a recursive table call

Only the length of the new frame is charged. All older frames may be
arbitrarily long. The returned frame is prepended to the child's answer.
-/

namespace GI.RAM.First.Affine.Control

def stack (deg : ℕ) := 31+(deg+12)

def bank (deg : ℕ) (s : State) (xs : Bits) := s.set (stack deg) xs

def suspend (deg : ℕ) := Program.seq (Driver.restore 1 0 2)
  (.seq (Driver.save 1 (stack deg) 2) (.op (.pop (stack deg))))

variable (deg : ℕ) (s : State) (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])

include h₁ h₂

theorem suspend_run (x xs z : Bits) :
    RunsTo (suspend deg) ((bank deg s xs).set 0 (Driver.frame x ++ z))
      ((bank deg s (Driver.frame x ++ xs)).set 0 z) (33*x.length+19) := by
  have a := Driver.restore_exec ((bank deg s xs).set 0 (Driver.frame x ++ z))
    (show 1 ≠ 0 by decide) (show 1 ≠ 2 by decide) (by decide) x z
    (by simp (disch := first | omega | unfold stack; omega) only [bank,State.set_other,h₁])
    (by simp (disch := first | omega | unfold stack; omega) only [bank,State.set_other,h₂])
    (State.set_here ..)
  rw [State.swap_set _ (show 1 ≠ 0 by decide),State.set_set] at a
  let u := (bank deg s xs).set 0 z
  have e : u.reg 1 = [] := by simp (disch := first | omega | unfold stack; omega) only [u,bank,State.set_other,h₁]
  have b := Driver.save_exec (u.set 1 x) (show 1 ≠ stack deg by unfold stack; omega)
    (show 1 ≠ 2 by decide) (by unfold stack; omega) x (State.set_here ..)
    (by simp (disch := first | omega | unfold stack; omega) only [u,bank,State.set_other,h₂])
  have h := a.seq (b.seq (Executes.op _ (.pop (stack deg))))
  rw [State.set_set,State.set_eq _ e,State.set_other _ (show stack deg ≠ 1 by unfold stack; omega),
    Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  simp only [u,bank,State.set_other _ (show stack deg ≠ 0 by unfold stack; omega),State.set_here,
    State.swap_set _ (show 0 ≠ stack deg by unfold stack; omega),State.set_set] at h
  exact h.within.mono (by omega)

theorem resume_run (x xs z : Bits) :
    RunsTo (Listed.pop (deg+12)) ((bank deg s (Driver.frame x ++ xs)).set 0 z)
      ((bank deg s xs).set 0 (x ++ z)) (26*x.length+11) :=
  Listed.pop_run _ s h₁ h₂ x xs z

end GI.RAM.First.Affine.Control
