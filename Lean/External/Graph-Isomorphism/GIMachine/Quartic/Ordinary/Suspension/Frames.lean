module

public import GIMachine.Quartic.Ordinary.Suspension.Transitions

@[expose] public section

/-!
# Frame operations on the two suspension registers

Each transfer uses a single scratch register. The exact charge
depends on the transferred word, independent of the unexamined
suffixes of both lists of frames.
-/

namespace GI.RAM.QuarticSuspension.Steps

open GI.RAM.Driver

def answer (k : ℕ) : Program :=
  .seq (clear 0) (.seq (restore 0 (32+k) (38+k)) (.op (.push (36+k) true)))

def unwind (k : ℕ) : Program :=
  .seq (.op (.pop (33+k)))
    (.seq (restore (34+k) (33+k) (38+k)) (.op (.push (36+k) true)))

def cleanup (k : ℕ) : Program :=
  .seq (.op (.pop (37+k))) (.seq (clear (34+k)) (clear (33+k)))

variable {k : ℕ} {s : State} (hs : Quiet k s) (tape stack x y w : Bits)
include hs

theorem descend_exec :
    Executes (save (34+k) (33+k) (38+k)) (saved k s tape stack x w)
      (initial k s tape (push w stack) x) (17*w.length+9) := by
  have a := save_exec (i := 34+k) (j := 33+k) (k := 38+k) (saved k s tape stack x w)
    (by omega) (by omega) (by omega) w (State.set_here ..) (spare tape stack x w hs _ (by omega))
  unfold saved at a
  rw [State.set_set,State.set_other _ (show 33+k ≠ 34+k by omega),get_stack,
      State.set_eq _ (free tape stack x hs _ (le_refl _)),put_stack] at a
  exact a

theorem answer_exec :
    Executes (answer k) (saved k s (frame y ++ tape) stack x w)
      (resumed k s tape stack y w) (1+(2*x.length+1)+(1+(16*y.length+7)+1)) := by
  have a := clear_exec _ 0 x (get_word k s (frame y ++ tape) stack x w)
  rw [put_word] at a
  have b := restore_exec (i := 0) (j := 32+k) (k := 38+k)
    (saved k s (frame y ++ tape) stack [] w) (by omega) (by omega) (by omega) y tape
    (get_word ..) (spare _ _ _ _ hs _ (by omega)) (get_tape ..)
  rw [put_word,put_tape] at b
  exact a.seq (b.seq (resume tape stack y w hs))

theorem unwind_exec :
    Executes (unwind k) (initial k s tape (push w stack) y)
      (resumed k s tape stack y w) (1+1+(1+(16*w.length+7)+1)) := by
  have a := Executes.op (initial k s tape (push w stack) y) (.pop (33+k))
  rw [Op.apply,get_stack,push,List.tail_cons,put_stack] at a
  have b := restore_exec (i := 34+k) (j := 33+k) (k := 38+k)
    (initial k s tape (frame w ++ stack) y) (by omega) (by omega) (by omega) w stack
    (free _ _ _ hs _ (le_refl _)) (free _ _ _ hs _ (by omega)) (get_stack ..)
  rw [State.swap_set _ (show 34+k ≠ 33+k by omega),put_stack] at b
  exact a.seq (b.seq (resume tape stack y w hs))

theorem cleanup_run :
    RunsTo (cleanup k) (stopped k s [] stack y w)
      (s.set 0 y) (8*(1+stack.length+w.length)) := by
  have a := dismiss [] stack y w hs (37+k) (by omega)
  have b := clear_exec (saved k s [] stack y w) (34+k) w (State.set_here ..)
  unfold saved at b
  rw [State.set_set,State.set_eq _ (free [] stack y hs _ (le_refl _))] at b
  have c := clear_exec _ (33+k) stack (get_stack k s [] stack y)
  have f : initial k s [] [] y = s.set 0 y := by
    rw [initial,base,State.set_eq _ (hs (32+k) (le_refl _)),
        State.set_eq _ (hs (33+k) (by omega))]
  rw [put_stack,f] at c
  exact (a.seq (b.seq c)).within.mono (by omega)

end GI.RAM.QuarticSuspension.Steps

