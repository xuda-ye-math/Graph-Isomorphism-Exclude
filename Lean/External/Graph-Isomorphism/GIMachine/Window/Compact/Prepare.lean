module

public import GIMachine.Window.Compact.Block
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Preparing the local reply for compression

The projection left the degree in register seven. The header need
not be recomputed. After the conversion the degree register and
all other scratch space are empty again.
-/

namespace GI.RAM.Window.Compact

open GI.Faithful

variable {n k : ℕ} (ps : List (Table n)) (p : Table n)

def source (s : State) (w : Bits) (n : ℕ) := (s.set 0 w).set 7 (ones n)

def relocate := Program.seq dropBit (transfer 7 17)

theorem relocate_run (s : State) (b : Bool) (w : Bits) (n : ℕ)
    (h₇ : s.reg 7 = []) (h₁₇ : s.reg 17 = []) :
    Executes relocate (source s (b :: w) n) ((s.set 0 w).set 17 (ones n))
      (5*n+3) := by
  have hr := (dropBit_run b w (source s (b :: w) n) (by simp [source])).seq
    (transfer_exec _ (show 7 ≠ 17 by decide) (ones n) (by simp [source]))
  simp (disch := decide) only [source,set_order,State.set_set,State.set_other,h₁₇,
    ones_length,ones_reverse,List.append_nil] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 7 = [] from h₇)] at hr
  rw [show 5*n+3 = 1+1+(5*n+1) by omega]
  exact hr

def prepare := Program.seq (.seq relocate WindowInput.convertCoset) (clear 17)

theorem prepare_run {s : State} (hs : vacant k s) :
    RunsTo prepare (source s (localReply ps p) n) (s.set 1 (WindowInput.groupBits ps p))
      (900*(n+1)^4*(ps.length+1) + 7*n + 6) := by
  let w := (Codec.permutation n).list.put ps ++ (Codec.permutation n).put p
  have hi := relocate_run s true w n (hs 7 (.inl (by decide))) (hs 17 (.inl (by decide)))
  have hp := WindowInput.convertCoset_run ps p [] ((s.set 0 w).set 17 (ones n))
    (by simp [w]) hs.input_ready.empty (State.set_here ..)
  have hr := (hi.within.seq hp).seq (clear_exec _ 17 (ones n) (by simp)).within
  simp (disch := decide) only [set_order,State.set_set,State.set_other,ones_length,
    hs 1 (.inl (by decide)),List.append_nil] at hr
  rw [State.set_eq _ (hs 0 (.inl (by decide))),
    set_order _ (show 1 < 17 by decide),State.set_set,
    State.set_eq _ (show (s.set 1 (WindowInput.groupBits ps p)).reg 17 = []
      from hs 17 (.inl (by decide)))] at hr
  exact hr.mono (by omega)

def reject := Program.seq absent (clear 7)

theorem reject_run {s : State} (hs : vacant k s) (n : ℕ) :
    RunsTo reject (source s [false] n) (s.set 1 [false]) (2*n+5) := by
  have hr := ((dropBit_run false [] (source s [false] n) (by simp [source])).seq
    (Executes.op _ (.push 1 false))).seq (clear_exec _ 7 (ones n) (by simp [Op.apply,source]))
  simp (disch := decide) only [source,Op.apply,Op.cost,set_order,State.set_set,State.set_other,
    ones_length,hs 1 (.inl (by decide))] at hr
  rw [State.set_eq _ (hs 0 (.inl (by decide))),
    State.set_eq _ (show (s.set 1 [false]).reg 7 = [] from hs 7 (.inl (by decide)))] at hr
  exact hr.within.mono (by omega)

end GI.RAM.Window.Compact
