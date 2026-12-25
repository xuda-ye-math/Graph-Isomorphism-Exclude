module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# A deterministic bit machine

A program is a finite syntax tree. Only statically named registers can be used as
stacks. Bit memory has variable-length binary addresses. A load or store charges
for every bit of its address, one data bit and a control step. Register names and
program labels are constants for each fixed program. No instruction takes a Lean
function as an operand.
-/

namespace GI

abbrev Bits := List Bool

namespace RAM

structure State where
  reg : Nat → Bits
  mem : Bits → Bool

def State.initial (input : Bits) : State :=
  ⟨fun i => if i = 0 then input else [], fun _ => false⟩

def State.set (s : State) (i : Nat) (w : Bits) : State :=
  { s with reg := fun j => if j = i then w else s.reg j }

@[simp] theorem State.set_here (s : State) (i : Nat) (w : Bits) :
    (s.set i w).reg i = w := by simp [set]

@[simp] theorem State.set_other (s : State) {i j : Nat} (h : j ≠ i) (w : Bits) :
    (s.set i w).reg j = s.reg j := by simp [set, h]

@[simp] theorem State.set_set (s : State) (i : Nat) (u v : Bits) :
    (s.set i u).set i v = s.set i v := by
  simp [set, funext_iff]
  intro x
  split <;> simp_all

inductive Test
  | empty (i : Nat)
  | nonempty (i : Nat)
  | top (i : Nat)

def Test.eval (s : State) : Test → Bool
  | .empty i => (s.reg i).isEmpty
  | .nonempty i => !(s.reg i).isEmpty
  | .top i => (s.reg i).headD false

inductive Op
  | push (i : Nat) (b : Bool)
  | pop (i : Nat)
  | load (addr dst : Nat)
  | store (addr src : Nat)

def Op.apply (s : State) : Op → State
  | .push i b => s.set i (b :: s.reg i)
  | .pop i => s.set i (s.reg i).tail
  | .load a i => s.set i (s.mem (s.reg a) :: s.reg i)
  | .store a i =>
    { s with mem := fun w => if w = s.reg a then (s.reg i).headD false else s.mem w }

def Op.cost (s : State) : Op → Nat
  | .push .. | .pop .. => 1
  | .load a _ | .store a _ => (s.reg a).length + 2

theorem Op.positive (s : State) (op : Op) : 0 < op.cost s := by
  cases op <;> simp [cost]

inductive Program
  | skip
  | op (action : Op)
  | seq (first second : Program)
  | branch (test : Test) (yes no : Program)
  | loop (test : Test) (body : Program)

/-- The pending commands are control information. A loop reuses its code. -/
structure Config where
  todo : List Program
  state : State

def step (p : Program) (k : List Program) (s : State) : Nat × Config :=
  match p with
  | .skip => (1, ⟨k, s⟩)
  | .op a => (a.cost s, ⟨k, a.apply s⟩)
  | .seq p q => (1, ⟨p :: q :: k, s⟩)
  | .branch t y n => (1, ⟨(if t.eval s then y else n) :: k, s⟩)
  | .loop t b => (1, ⟨if t.eval s then b :: .loop t b :: k else k, s⟩)

theorem step_positive (p : Program) (k : List Program) (s : State) :
    0 < (step p k s).1 := by
  cases p <;> simp [step, Op.positive]

/-- Exhaustion of fuel is distinct from halting. The cost is exact, and fuel
only bounds the number of transitions simulated by the evaluator. -/
def run : Nat → Config → Option (Nat × State)
  | _, ⟨[], s⟩ => some (0, s)
  | 0, ⟨_ :: _, _⟩ => none
  | fuel + 1, ⟨p :: k, s⟩ =>
    let (c, next) := step p k s
    (run fuel next).map fun r => (c + r.1, r.2)

/-- Finite execution from the given configuration until the program halts. -/
inductive Halts : Config → Nat → State → Prop
  | done (s : State) : Halts ⟨[], s⟩ 0 s
  | next {p : Program} {k : List Program} {s t : State} {c n : Nat} {cfg : Config}
      (move : step p k s = (c, cfg)) (tail : Halts cfg n t) :
      Halts ⟨p :: k, s⟩ (c + n) t

def RunsIn (p : Program) (input output : Bits) (limit : Nat) : Prop :=
  ∃ c s, Halts ⟨[p], State.initial input⟩ c s ∧
    s.reg 1 = output ∧ input.length + c + output.length ≤ limit

end RAM
end GI
