module

public import Isomorphism.LogSquared.ReplayRAM.Stack

@[expose] public section

/-! # Decode a turn into a stack push or a full reply -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

def stop (k : ℕ) : Program :=
  .branch (.top 0)
    (.seq (.op (.pop 0)) (.seq (pack k) (.op (.push (regs k).mode true))))
    (.seq (.op (.pop 0)) (.op (.push (regs k).mode false)))

theorem tag (k : ℕ) (s : State) (b : Bool) (u l : Bits) :
    Test.eval ((regs k).state s (b :: u) l) (.top 0) = b := by
  simp [Test.eval,Registers.state,regs,show 0 ≠ 30+k by omega]

variable {k : ℕ} {s : State} (h : ready k s)
include h

theorem send (q l w : Bits) :
    RunsTo (stop k) ((regs k).state s (true :: (Driver.frame w ++ q)) l)
      ((regs k).start s q (true :: (Driver.frame w ++ l))) (33*w.length+22) := by
  unfold stop
  have a := (remove k s (Driver.frame w ++ q) l true).seq
    ((pack_run h q l w).seq (set_mode h _ _ true))
  exact (RunsTo.choose_yes (tag ..) a.within).mono (by omega)

theorem finish (a l : Bits) :
    RunsTo (stop k) ((regs k).state s (false :: a) l) ((regs k).returned s a l) 4 := by
  exact RunsTo.choose_no (tag ..) ((remove k s a l false).seq (set_mode h _ _ false)).within

end GI.LogSquared.Replay
end
