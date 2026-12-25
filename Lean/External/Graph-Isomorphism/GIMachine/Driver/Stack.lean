module

public import GIMachine.Stack
public import GIMachine.Bounded
public import GIModel.Codec

@[expose] public section

/-!
# A stack for recursively executed query plans

The control stack has a false root delimiter. A suspended request
places a true marker and a self-delimiting saved word above the old
stack. The slot carries a request on entry and an answer on return.
The mode register is empty between calls to the whole routine.
-/

namespace GI.RAM.Driver

def bit : Codec Bool where
  put b := [b]
  read
    | [] => none
    | b :: w => some (b,w)
  spec := by
    intro w b tail
    cases w <;> simp

def frame (saved : Bits) : Bits := bit.list.put saved

theorem frame_read (saved tail : Bits) :
    bit.list.read (frame saved ++ tail) = some (saved,tail) :=
  Codec.read_put _ _ _

theorem frame_unique {a b s t : Bits} (h : frame a ++ s = frame b ++ t) :
    a = b ∧ s = t := by
  have he := congrArg bit.list.read h
  rw [frame_read, frame_read] at he
  exact Prod.mk.inj (Option.some.inj he)

theorem frame_word (w : Bits) : frame w = Codec.nat.put w.length ++ w := by
  have he : w.flatMap bit.put = w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons, ih]
      rfl
  simp only [frame, Codec.list, he]

theorem frame_length (w : Bits) : (frame w).length = 2*w.length + 1 := by
  rw [frame_word, List.length_append, Codec.nat_length]
  omega

structure Registers where
  slot : ℕ
  stack : ℕ
  mode : ℕ
  stack_slot : stack ≠ slot
  mode_slot : mode ≠ slot
  mode_stack : mode ≠ stack

structure Code where
  enter : Program
  resume : Program

inductive Entry where
  | start (request : Bits)
  | resume (reply saved : Bits)

namespace Registers

variable (R : Registers) (s : State)

def state (w tail : Bits) : State := (s.set R.slot w).set R.stack tail

def flag (w tail : Bits) (b : Bool) : State := (R.state s w tail).set R.mode [b]

def start (w tail : Bits) : State := R.flag s w tail true

def returned (w tail : Bits) : State := R.flag s w tail false

theorem state_mode (w tail : Bits) : (R.state s w tail).reg R.mode = s.reg R.mode := by
  simp [state,R.mode_stack,R.mode_slot]

theorem state_tail (w : Bits) : R.state s w (s.reg R.stack) = s.set R.slot w := by
  exact State.set_eq _ (State.set_other s R.stack_slot w)

theorem pop_mode (w tail : Bits) (b : Bool) (hm : s.reg R.mode = []) :
    Executes (.op (.pop R.mode)) (R.flag s w tail b) (R.state s w tail) 1 := by
  have he := Executes.op (R.flag s w tail b) (.pop R.mode)
  simp only [flag,Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at he
  rw [State.set_eq _ ((R.state_mode s w tail).trans hm)] at he
  exact he

theorem pop_stack (w tail : Bits) (b : Bool) :
    Executes (.op (.pop R.stack)) (R.state s w (b :: tail)) (R.state s w tail) 1 := by
  simpa only [state,Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] using
    Executes.op (R.state s w (b :: tail)) (.pop R.stack)

theorem test_stack (w tail : Bits) (b : Bool) :
    Test.eval (R.returned s w (b :: tail)) (.top R.stack) = b := by
  simp [Test.eval,returned,flag,state,Ne.symm R.mode_stack]

end Registers

namespace Entry

def body (B : Code) : Entry → Program
  | .start _ => B.enter
  | .resume _ _ => B.resume

def active (R : Registers) (s : State) (tail : Bits) : Entry → State
  | .start w => R.start s w tail
  | .resume reply saved => R.returned s reply (true :: (frame saved ++ tail))

def input (R : Registers) (s : State) (tail : Bits) : Entry → State
  | .start w => R.state s w tail
  | .resume reply saved => R.state s reply (frame saved ++ tail)

def ticks : Entry → ℕ
  | .start _ => 4
  | .resume _ _ => 7

end Entry

end GI.RAM.Driver
