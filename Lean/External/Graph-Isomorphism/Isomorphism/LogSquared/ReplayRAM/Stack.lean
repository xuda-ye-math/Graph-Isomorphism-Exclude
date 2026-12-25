module

public import Isomorphism.LogSquared.ReplayRAM.Slots

@[expose] public section

/-! # Save a suspended turn and recover it over an arbitrary suffix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

def pack (k : ℕ) := shift 0 (30+k) (32+k) (33+k)
def unpack (k : ℕ) := shift (30+k) 0 (32+k) (33+k)

variable {k : ℕ} {s : State} (h : ready k s)
include h

theorem pack_run (u l w : Bits) :
    Executes (pack k) ((regs k).state s (Driver.frame w ++ u) l)
      ((regs k).state s u (true :: (Driver.frame w ++ l))) (33*w.length+17) :=
  shift_run s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (h.1 (32+k) (by omega)) (h.1 (33+k) (by omega)) u l w

theorem unpack_run (l u w : Bits) :
    Executes (unpack k) ((regs k).state s u (Driver.frame w ++ l))
      ((regs k).state s (Deck.resumed w u) l) (33*w.length+17) := by
  have a := shift_run s (i := 30+k) (j := 0) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (h.1 (32+k) (by omega)) (h.1 (33+k) (by omega)) l u w
  rw [State.swap_set _ (show 30+k ≠ 0 by omega), State.swap_set _ (show 30+k ≠ 0 by omega)] at a
  exact a

theorem set_mode (u l : Bits) (b : Bool) :
    Executes (.op (.push (regs k).mode b)) ((regs k).state s u l)
      ((regs k).flag s u l b) 1 := by
  simpa only [Op.apply,Op.cost,Registers.state_mode,mode h,Registers.flag] using
    Executes.op ((regs k).state s u l) (.push (regs k).mode b)

omit h in
theorem remove (k : ℕ) (s : State) (u l : Bits) (b : Bool) :
    Executes (.op (.pop 0)) ((regs k).state s (b :: u) l)
      ((regs k).state s u l) 1 := by
  simpa only [Op.apply,Op.cost,Registers.state,regs,State.set_other _ (show 0 ≠ 30+k by omega),
    State.set_here,List.tail_cons,State.swap_set _ (show 30+k ≠ 0 by omega),State.set_set] using
    Executes.op ((regs k).state s (b :: u) l) (.pop 0)

end GI.LogSquared.Replay
end
