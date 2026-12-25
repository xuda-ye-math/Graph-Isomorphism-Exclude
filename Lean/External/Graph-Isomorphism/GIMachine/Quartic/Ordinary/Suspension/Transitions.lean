module

public import GIMachine.Quartic.Ordinary.Suspension.Data

@[expose] public section

/-!
# Local register transitions for suspended calls

The saved word remains in place while an external reply is read.
The stack and tape are changed separately, and all scratch
registers are free again at the end of a frame operation.
-/

namespace GI.RAM.QuarticSuspension.Steps

open GI.RAM.Driver

def saved (k : ℕ) (s : State) (tape stack x w : Bits) :=
  (initial k s tape stack x).set (34+k) w

variable (k : ℕ) (s : State) (tape stack x w : Bits)

theorem get_stack :
    (initial k s tape stack x).reg (33+k) = stack := by
  simp (disch := omega) [initial,base]

theorem get_tape :
    (saved k s tape stack x w).reg (32+k) = tape := by
  simp (disch := omega) [saved,initial,base]

theorem get_word :
    (saved k s tape stack x w).reg 0 = x := by
  simp (disch := omega) [saved,initial]

theorem put_stack (tail : Bits) :
    (initial k s tape stack x).set (33+k) tail = initial k s tape tail x := by
  unfold initial base
  rw [State.swap_set _ (show 0 ≠ 33+k by omega),State.set_set]

theorem put_tape (tail : Bits) :
    (saved k s tape stack x w).set (32+k) tail = saved k s tail stack x w := by
  unfold saved initial base
  rw [State.swap_set _ (show 34+k ≠ 32+k by omega),
      State.swap_set _ (show 0 ≠ 32+k by omega),
      State.swap_set _ (show 33+k ≠ 32+k by omega),State.set_set]

theorem put_word (y : Bits) :
    (saved k s tape stack x w).set 0 y = saved k s tape stack y w := by
  unfold saved initial
  rw [State.swap_set _ (show 34+k ≠ 0 by omega),State.set_set]

variable {k s} (hs : Quiet k s)
include hs

theorem free (i : ℕ) (hi : 34+k ≤ i) :
    (initial k s tape stack x).reg i = [] := by
  simp (disch := omega) [initial,base,hs i (by omega)]

theorem spare (i : ℕ) (hi : 35+k ≤ i) :
    (saved k s tape stack x w).reg i = [] := by
  rw [saved,State.set_other _ (show i ≠ 34+k by omega)]
  exact free tape stack x hs _ (by omega)

theorem empty :
    saved k s tape stack x [] = initial k s tape stack x :=
  State.set_eq _ (free tape stack x hs _ (le_refl _))

theorem dismiss (i : ℕ) (hi : 35+k ≤ i) :
    Executes (.op (.pop i)) ((saved k s tape stack x w).set i [true])
      (saved k s tape stack x w) 1 := by
  have a := Executes.op ((saved k s tape stack x w).set i [true]) (.pop i)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at a
  rwa [State.set_eq _ (spare tape stack x w hs i hi)] at a

theorem resume :
    Executes (.op (.push (36+k) true)) (saved k s tape stack x w)
      (resumed k s tape stack x w) 1 := by
  have a := Executes.op (saved k s tape stack x w) (.push (36+k) true)
  rw [Op.apply,spare tape stack x w hs _ (by omega)] at a
  exact a

def exit (k : ℕ) (b : Bool) : Program :=
  .seq (.op (.push 0 b)) (.op (.push (37+k) true))

theorem exit_exec (b : Bool) :
    Executes (exit k b) (saved k s tape stack x w)
      (stopped k s tape stack (b :: x) w) 3 := by
  have a := Executes.op (saved k s tape stack x w) (.push 0 b)
  rw [Op.apply,get_word,put_word] at a
  have c := Executes.op (saved k s tape stack (b :: x) w) (.push (37+k) true)
  rw [Op.apply,spare tape stack (b :: x) w hs _ (by omega)] at c
  exact a.seq c

omit hs in
theorem pop (k : ℕ) (s : State) (b : Bool) :
    Executes (.op (.pop 0)) (saved k s tape stack (b :: x) w)
      (saved k s tape stack x w) 1 := by
  have a := Executes.op (saved k s tape stack (b :: x) w) (.pop 0)
  rw [Op.apply,get_word,List.tail_cons,put_word] at a
  exact a

end GI.RAM.QuarticSuspension.Steps

