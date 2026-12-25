module

public import GIMachine.First.Quartic.Lower.Control
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# A finite interpreter for label subproblems

The local block issues a tail transfer, a final reply, or a suspended
call. In the last case a single private stack stores the continuation.
The child's reply is delivered next to the saved, length-delimited
word. Only the newly written continuation contributes to the charge.
-/

namespace GI.RAM.First.Quartic.LabelStack

open Affine.Control Sweep Listed

inductive Jump where
  | done (answer : Bits)
  | tail (task : Bits)
  | call (saved task : Bits)

def save (saved : Bits) := lower (Driver.frame saved)

def Jump.word : Jump → Bits
  | .done z => false :: back z
  | .tail x => false :: lower x
  | .call k x => true :: (Driver.frame (save k) ++ lower x)

def release (deg : ℕ) := Program.branch (.top 0) (.seq popZero (suspend deg)) popZero

def control (deg : ℕ) (p : Block) : Affine.Control.Code :=
  ⟨p.seq (.basic (release deg)), p, p⟩

def front := Program.seq (.op (.push 0 true))
  (.seq (.op (.push 0 true)) (.op (.push 0 true)))

def compile (deg : ℕ) (p : Block) := Block.seq (.basic front) (program deg (control deg p))

variable {Q : Type} {P : Q → State → State → Prop} {deg : ℕ} {p : Block}
    {s : State} {log : List Q} {fee : ℕ} {x z k xs y : Bits}

theorem front_run (s : State) (w : Bits) :
    RunsTo front (s.set 0 w) (s.set 0 (lower w)) 5 := by
  have h := (Executes.op (s.set 0 w) (.push 0 true)).seq
    ((Executes.op _ (.push 0 true)).seq (Executes.op _ (.push 0 true)))
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

theorem plain (s : State) (w : Bits) :
    RunsTo (release deg) (s.set 0 (false::w)) (s.set 0 w) 2 :=
  RunsTo.choose_no rfl (popZero_run s false w)

theorem pause (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = []) (k x xs : Bits) :
    RunsTo (release deg) ((bank deg s xs).set 0 (Jump.call k x).word)
      ((bank deg s (Driver.frame (save k) ++ xs)).set 0 (lower x)) (33*(save k).length+22) := by
  have r := (popZero_run (bank deg s xs) true (Driver.frame (save k) ++ lower x)).seq
    (suspend_run deg s h₁ h₂ (save k) xs (lower x))
  exact (RunsTo.choose_yes (b := .top 0) (q := popZero) rfl r).mono (by omega)

theorem done (h : LocalRun P p (s.set 0 x) (s.set 0 (Jump.done z).word) log fee) :
    Moves deg (control deg p) P (s.set 0 (lower x)) (s.set 0 (back z)) log (fee+12) :=
  fun r => Segment.mono (lower_run (deg := deg) (c := control deg p) x
    (h.before (plain s (back z)))) (by omega) r

theorem tail (h : LocalRun P p (s.set 0 x) (s.set 0 (Jump.tail y).word) log fee) :
    Moves deg (control deg p) P (s.set 0 (lower x)) (s.set 0 (lower y)) log (fee+12) :=
  fun r => Segment.mono (lower_run (deg := deg) (c := control deg p) x
    (h.before (plain s (lower y)))) (by omega) r

theorem call (h₁ : s.reg 1 = []) (h₂ : s.reg 2 = [])
    (h : LocalRun P p ((bank deg s xs).set 0 x)
      ((bank deg s xs).set 0 (Jump.call k y).word) log fee) :
    Moves deg (control deg p) P ((bank deg s xs).set 0 (lower x))
      ((bank deg s (Driver.frame (save k) ++ xs)).set 0 (lower y))
        log (fee+33*(save k).length+32) :=
  fun r => Segment.mono (lower_run (deg := deg) (c := control deg p) x
    (h.before (pause h₁ h₂ k y xs))) (by omega) r

theorem restored (k y : Bits) : save k ++ y = lower (Labels.pair k y) := by
  rw [save,Driver.frame_word]
  rfl

end GI.RAM.First.Quartic.LabelStack
