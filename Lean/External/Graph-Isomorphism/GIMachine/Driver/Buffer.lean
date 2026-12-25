module

public import GIMachine.Driver.Frames
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Local code using a plain register for its continuation

One register contains the saved word and one temporary register suffices
for transfers. The compiler adds the marker and length while descending,
reads the frame on return and clears its temporary register in both cases.
-/

namespace GI.RAM.Driver

structure Buffer (R : Registers) where
  saved : ℕ
  temp : ℕ
  saved_temp : saved ≠ temp
  saved_stack : saved ≠ R.stack
  saved_mode : saved ≠ R.mode
  saved_slot : saved ≠ R.slot
  temp_stack : temp ≠ R.stack
  temp_mode : temp ≠ R.mode
  temp_slot : temp ≠ R.slot

def Entry.bytes : Entry → ℕ
  | .start _ => 0
  | .resume _ saved => saved.length

namespace Buffer

variable {R : Registers} (P : Buffer R)

def clean (s : State) : Prop := s.reg P.saved = [] ∧ s.reg P.temp = []

def input (s : State) (tail : Bits) : Entry → State
  | .start w => R.state s w tail
  | .resume a saved => (R.state s a tail).set P.saved saved

def child (s : State) (tail request saved : Bits) :=
  (R.start s request tail).set P.saved saved

def packing : Program :=
  .branch (.top R.mode) (save P.saved R.stack P.temp) .skip

def unpacking : Program := restore P.saved R.stack P.temp

def preparedCode (B : Code) : Code := ⟨B.enter, .seq P.unpacking B.resume⟩

def compile (B : Code) : Code :=
  ⟨.seq B.enter P.packing, .seq (P.preparedCode B).resume P.packing⟩

theorem body (B : Code) (e : Entry) :
    e.body (P.compile B) = (e.body (P.preparedCode B)).seq P.packing := by
  cases e <;> rfl

variable {s : State}

theorem input_length (hs : P.clean s) (tail : Bits) (e : Entry) :
    ((P.input s tail e).reg P.saved).length = e.bytes := by
  cases e <;> simp [input,Entry.bytes,Registers.state,P.saved_slot,P.saved_stack,hs.1]

theorem growth (hs : P.clean s) {tail request saved : Bits} {e : Entry} {n : ℕ} {p : Program}
    (h : RunsTo p (P.input s tail e) (P.child s tail request saved) n) :
    saved.length ≤ e.bytes + n := by
  have he := register_length h P.saved
  rw [P.input_length hs, child, State.set_here] at he
  exact he

theorem unpack (hs : P.clean s) (tail reply saved : Bits) :
    Executes P.unpacking (R.state s reply (frame saved ++ tail))
      ((R.state s reply tail).set P.saved saved) (16*saved.length+7) := by
  have he := restore_exec (R.state s reply (frame saved ++ tail))
    P.saved_stack P.saved_temp P.temp_stack.symm saved tail
    (by simp [Registers.state,P.saved_stack,P.saved_slot,hs.1])
    (by simp [Registers.state,P.temp_stack,P.temp_slot,hs.2]) (State.set_here ..)
  rw [State.swap_set _ P.saved_stack] at he
  simp only [Registers.state,State.set_set] at he
  exact he

theorem pack (hs : P.clean s) (tail request saved : Bits) :
    Executes P.packing (P.child s tail request saved)
      (R.start s request (true :: (frame saved ++ tail))) (17*saved.length+10) := by
  have he := save_exec (P.child s tail request saved)
    P.saved_stack P.saved_temp P.temp_stack.symm saved (State.set_here ..)
    (by simp [child,Registers.start,Registers.flag,Registers.state,
      P.saved_temp.symm,P.temp_stack,P.temp_slot,P.temp_mode,hs.2])
  have hc : (R.start s request tail).reg P.saved = [] := by
    simp [Registers.start,Registers.flag,Registers.state,P.saved_stack,P.saved_mode,P.saved_slot,hs.1]
  have ht : Test.eval (P.child s tail request saved) (.top R.mode) = true := by
    simp [Test.eval,child,Registers.start,Registers.flag,P.saved_mode.symm]
  have hu : (P.child s tail request saved).reg R.stack = tail := by
    simp [child,Registers.start,Registers.flag,Registers.state,P.saved_stack.symm,R.mode_stack.symm]
  rw [hu,child,State.set_set,State.set_eq _ hc] at he
  simp only [Registers.start,Registers.flag,Registers.state,State.swap_set _ R.mode_stack,
    State.set_set] at he
  rw [show 17*saved.length+10 = 1+(17*saved.length+9) by omega]
  exact Executes.choose_yes ht he

theorem done (tail reply : Bits) :
    Executes P.packing (R.returned s reply tail) (R.returned s reply tail) 2 :=
  Executes.choose_no (by simp [Test.eval,Registers.returned,Registers.flag]) (.skip _)

end Buffer
end GI.RAM.Driver
