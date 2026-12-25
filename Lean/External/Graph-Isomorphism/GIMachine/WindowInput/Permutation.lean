module

public import GIMachine.WindowInput.Inverse
public import GIMachine.WindowInput.Isolate

@[expose] public section

/-!
# Encoding both directions of one permutation

The temporary inverse table above register one's previous contents is
consumed before the forward table. Register fourteen then holds the
two arrays in the order required by the external procedure.
-/

namespace GI.RAM.WindowInput

open Window

variable {n : ℕ} (p : Table n)

def render := Program.seq writeInverse (.seq encodeRow encodeForward)

theorem render_run (s : State) (h₁₃ : s.reg 13 = (Codec.permutation n).put p)
    (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = []) (hd : emptyDigits s) (hs : emptySearch s) :
    RunsTo render s (((s.set 7 []).set 13 []).set 14 (both p ++ s.reg 14))
      (340*(n+1)^4) := by
  have he := (writeInverse_run p s h₁₃ h₇ h₂ hd hs).seq
    ((encodeRow_run p⁻¹ ((s.set 7 []).set 1 ((Codec.permutation n).put p⁻¹ ++ s.reg 1))
      (s.reg 1) (State.set_here ..) (by simp [h₂]) hd).seq
      (encodeForward_run p _ (by simp [h₁₃]) (by simp [h₂]) hd))
  simp (disch := decide) only [set_order, State.set_here, State.set_other,
    State.set_set] at he
  rw [State.set_eq _ (show (s.set 7 []).reg 1 = s.reg 1 from rfl)] at he
  rw [both,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

def emptyTable (s : State) :=
  s.reg 2 = [] ∧ emptyDigits s ∧ s.reg 7 = [] ∧ emptySearch s ∧
    s.reg 12 = [] ∧ s.reg 13 = []

def encodePerm := Program.seq isolate render

theorem encodePerm_run (w : Bits) (s : State)
    (h : s.reg 0 = (Codec.permutation n).put p ++ w) (hd : emptyTable s) :
    RunsTo encodePerm s ((s.set 0 w).set 14 (both p ++ s.reg 14)) (400*(n+1)^4) := by
  obtain ⟨h₂,he,h₇,hs,h₁₂,h₁₃⟩ := hd
  have hr := (isolate_run p w s h h₂ he.2.1 h₇ h₁₂ h₁₃).seq
    (render_run p _ (State.set_here ..) (by simp) (by simp [h₂]) he hs)
  simp (disch := decide) only [set_order, State.set_other, State.set_set] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 7 = [] from h₇),
    State.set_eq _ (show (s.set 0 w).reg 13 = [] from h₁₃)] at hr
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput
