module

public import GIMachine.Driver.Frames
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Register conventions for a tagged stack controller

The answer tape and return stack lie below the saved and stop registers
reserved for the source compiler. The mode bit selects resumption. A
nonempty exit register stops the loop, leaving the stack for one final
cleanup. All bounds apply to finite programs on the original state.
-/

namespace GI.RAM.QuarticSuspension

open GI.RAM.Driver

def Quiet (k : ℕ) (s : State) := ∀ i, 32 + k ≤ i → s.reg i = []

def base (k : ℕ) (s : State) (tape stack : Bits) : State :=
  (s.set (32+k) tape).set (33+k) stack

def initial (k : ℕ) (s : State) (tape stack word : Bits) :=
  (base k s tape stack).set 0 word

def paused (k : ℕ) (s : State) (tape stack word saved : Bits) :=
  ((initial k s tape stack word).set (34+k) saved).set (35+k) [true]

def resumed (k : ℕ) (s : State) (tape stack word saved : Bits) :=
  ((initial k s tape stack word).set (34+k) saved).set (36+k) [true]

def stopped (k : ℕ) (s : State) (tape stack word saved : Bits) :=
  ((initial k s tape stack word).set (34+k) saved).set (37+k) [true]

def push (w stack : Bits) := true :: (frame w ++ stack)

structure Control (k : ℕ) where
  react : Program
  cleanup : Program
  descend : ∀ (s : State), Quiet k s → ∀ tape stack x w,
    RunsTo react (paused k s tape stack (true :: x) w)
      (initial k s tape (push w stack) x) (64 * (1 + w.length))
  consume : ∀ (s : State), Quiet k s → ∀ tape stack x y w,
    RunsTo react (paused k s (frame y ++ tape) stack (false :: x) w)
      (resumed k s tape stack y w) (64 * (1 + x.length + y.length))
  interrupt : ∀ (s : State), Quiet k s → ∀ stack x w,
    RunsTo react (paused k s [] stack (false :: x) w)
      (stopped k s [] stack (true :: x) w) 64
  back : ∀ (s : State), Quiet k s → ∀ tape stack y w,
    RunsTo react (initial k s tape (push w stack) y)
      (resumed k s tape stack y w) (64 * (1 + w.length))
  finish : ∀ (s : State), Quiet k s → ∀ tape y,
    RunsTo react (initial k s tape [] y)
      (stopped k s tape [] (false :: y) []) 64
  clean : ∀ (s : State), Quiet k s → ∀ stack y w,
    RunsTo cleanup (stopped k s [] stack y w)
      (s.set 0 y) (8 * (1 + stack.length + w.length))

end GI.RAM.QuarticSuspension
