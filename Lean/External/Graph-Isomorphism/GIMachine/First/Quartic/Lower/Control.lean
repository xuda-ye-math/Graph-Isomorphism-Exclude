module

public import GIMachine.First.Affine.Control.Dispatch

@[expose] public section

/-!
# Returning from a lower traversal

The control loop distinguishes an empty stack from an encoded return
frame. A nonempty stack restores its frame before the child's answer.
At the root the stop bit is removed and no saved word survives.
-/

namespace GI.RAM.First.Affine.Control

open Sweep Listed

variable {Q : Type} {P : Q → State → State → Prop} {deg : ℕ} {c : Code}
    {s : State} {xs x z w : Bits} {n : ℕ} {qs : List Q}

theorem resume (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (x xs z : Bits) :
    Moves deg c P ((bank deg s (Driver.frame x ++ xs)).set 0 (back z))
      ((bank deg s xs).set 0 (x ++ z)) [] (21 + 26 * x.length) := by
  have h := resume_run deg s h₁ h₂ x xs z
  have htest : Test.eval ((bank deg s (Driver.frame x ++ xs)).set 0 z) (.empty (stack deg))
      = false := by
    rw [Test.eval, State.set_other _ (show stack deg ≠ 0 by unfold stack; omega),
      bank, State.set_here]
    exact frame_test x xs
  have step : RunsTo (complete deg) ((bank deg s (Driver.frame x ++ xs)).set 0 z)
      ((bank deg s xs).set 0 (x ++ z)) (1 + (26 * x.length + 11)) :=
    RunsTo.choose_no htest h
  intro _ _ _ next
  exact Segment.mono (m := 21 + 26 * x.length)
    (dispatch (deg := deg) (c := c) false false z (LocalRun.basic step)) (by omega) next

theorem result (hs : s.reg (stack deg) = []) (z : Bits) :
    Moves deg c P (s.set 0 (back z)) (s.set 0 (false :: z)) [] 11 := by
  have h := Executes.op (s.set 0 z) (.push 0 false)
  rw [Op.apply, State.set_here, State.set_set] at h
  have htest : Test.eval (s.set 0 z) (.empty (stack deg)) = true := by
    rw [Test.eval, State.set_other _ (show stack deg ≠ 0 by unfold stack; omega), hs]
    rfl
  have step : RunsTo (complete deg) (s.set 0 z) (s.set 0 (false :: z)) 2 :=
    RunsTo.choose_yes htest h.within
  intro _ _ _ next
  exact dispatch (deg := deg) (c := c) false false z (LocalRun.basic step) next

theorem finish (hs : s.reg (stack deg) = [])
    (h : Moves deg c P (s.set 0 w) (s.set 0 (back z)) qs n) :
    LocalRun P (program deg c) (s.set 0 w) (s.set 0 z) qs (n + 14) := by
  have step : Moves deg c P (s.set 0 w) (s.set 0 (false :: z)) (qs ++ []) (n + 11) :=
    fun next => Segment.append h (result hs z) next
  rw [List.append_nil] at step
  exact ((Segment.finish step rfl).before (popZero_run s false z)).mono (by omega)

theorem child (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (h : Moves deg c P ((bank deg s (Driver.frame x ++ xs)).set 0 w)
      ((bank deg s (Driver.frame x ++ xs)).set 0 (back z)) qs n) :
    Moves deg c P ((bank deg s (Driver.frame x ++ xs)).set 0 w)
      ((bank deg s xs).set 0 (x ++ z)) qs (n + (21 + 26 * x.length)) := by
  intro _ _ _ next
  have step := Segment.append h (resume h₁ h₂ x xs z) next
  rwa [List.append_nil] at step

end GI.RAM.First.Affine.Control
