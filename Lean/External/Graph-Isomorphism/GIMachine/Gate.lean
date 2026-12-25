module

public import GIMachine.Bounded

@[expose] public section

/-!
# Compositional Boolean tests on a finite program

A gate is a source-level macro with two exit blocks. Every generated
program is finite. A correct gate restores the entire starting state
before entering its selected exit, and pays for its own control work.
-/

namespace GI.RAM

abbrev Gate := Program → Program → Program

namespace Gate

def Holds (g : Gate) (s : State) (answer : Bool) (bound : Nat) : Prop :=
  ∀ ⦃yes no : Program⦄ ⦃t : State⦄ ⦃n : Nat⦄,
    RunsTo (if answer then yes else no) s t n → RunsTo (g yes no) s t (bound + n)

def negate (g : Gate) : Gate := fun yes no => g no yes

def both (g k : Gate) : Gate := fun yes no => g (k yes no) no

def either (g k : Gate) : Gate := fun yes no => g yes (k yes no)

def agrees (g k : Gate) : Gate := fun yes no => g (k yes no) (k no yes)

def around (enter leave : Program) (g : Gate) : Gate :=
  fun yes no => .seq enter (g (.seq leave yes) (.seq leave no))

def bit (g : Gate) (out : Nat) := g (.op (.push out true)) (.op (.push out false))

variable {g k : Gate} {s t : State} {a b : Bool} {u v : Nat}

theorem Holds.mono (h : Holds g s a u) (hu : u ≤ v) : Holds g s a v := by
  intro yes no t n tail
  exact (h tail).mono (by omega)

theorem Holds.negate (h : Holds g s a u) : Holds (negate g) s (!a) u := by
  intro yes no t n tail
  exact h (by cases a <;> exact tail)

theorem Holds.both (h : Holds g s a u) (f : Holds k s b v) :
    Holds (both g k) s (a && b) (u + v) := by
  intro yes no t n tail
  rw [Nat.add_assoc]
  apply h
  cases a with
  | false => exact tail.mono (by omega)
  | true => exact f tail

theorem Holds.either (h : Holds g s a u) (f : Holds k s b v) :
    Holds (either g k) s (a || b) (u + v) := by
  intro yes no t n tail
  rw [Nat.add_assoc]
  apply h
  cases a with
  | false => exact f tail
  | true => exact tail.mono (by omega)

theorem Holds.agrees (h : Holds g s a u) (f : Holds k s b v) :
    Holds (agrees g k) s (a == b) (u + v) := by
  intro yes no t n tail
  rw [Nat.add_assoc]
  apply h
  cases a with
  | false => exact f (yes := no) (no := yes) (by cases b <;> exact tail)
  | true => exact f (yes := yes) (no := no) (by cases b <;> exact tail)

theorem Holds.around {enter leave : Program} {w : Nat} (he : RunsTo enter s t u)
    (h : Holds g t a v) (hl : RunsTo leave t s w) :
    Holds (around enter leave g) s a (u + v + w + 2) := by
  intro yes no z n tail
  have h' : RunsTo (if a then .seq leave yes else .seq leave no) t z (1+w+n) := by
    cases a <;> exact hl.seq tail
  exact (he.seq (h h')).mono (by omega)

theorem Holds.bit (h : Holds g s a u) (out : Nat) :
    RunsTo (bit g out) s (s.set out (a :: s.reg out)) (u+1) := by
  apply h
  cases a <;> exact (Executes.op _ _).within

end Gate
end GI.RAM
