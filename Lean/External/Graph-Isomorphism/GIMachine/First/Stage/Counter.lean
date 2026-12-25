module

public import GIMachine.First.Sweep.Bounded
public import GIMachine.First.Sweep.Control

@[expose] public section

/-!
# A forward cursor with a reverse accumulator

Two nested loops will use separate cursor pairs and a common output
register. Each cursor begins at zero and advances after its body. The
remaining count is tested before the body, including for empty lists.
-/

namespace GI.RAM.First.Stage

open Sweep

variable (deg j : ℕ)

def buffer (s : State) (b : Bits) := s.set (40+deg) b.reverse

def cursor (j : ℕ) (s : State) (i n : ℕ) :=
  (s.set j (ones i)).set (j+1) (ones n)

def bump (j : ℕ) := Program.seq (.op (.push j true)) (.op (.pop (j+1)))

def traverse (j : ℕ) (body : Block) :=
  Block.loop (.nonempty (j+1)) (.seq body (.basic (bump j)))

def sweep (body : Block) :=
  Block.seq (.basic (copy (35+deg) (j+1) (41+deg)))
    (.seq (traverse j body) (.basic (clear j)))

variable {deg j : ℕ}

theorem bump_run (hj : j ≤ 38+deg) (s : State) (i n : ℕ) (b : Bits) :
    RunsTo (bump j) (buffer deg (cursor j s i (n+1)) b)
      (buffer deg (cursor j s (i+1) n) b) 3 := by
  have h := (Executes.op (buffer deg (cursor j s i (n+1)) b) (.push j true)).seq
    (Executes.op _ (.pop (j+1)))
  simp (disch := omega) only [Op.apply, Op.cost, buffer, cursor, State.set_other, State.set_here,
    ones_succ, List.tail_cons] at h
  rw [State.swap_set _ (show 40+deg ≠ j by omega), State.swap_set _ (show j+1 ≠ j by omega),
    State.set_set, State.swap_set _ (show 40+deg ≠ j+1 by omega), State.set_set] at h
  rw [← ones_succ, ← ones_succ] at h
  exact h.within

theorem start_run (lo : 36+deg ≤ j) (hi : j ≤ 38+deg) (m : ℕ) (s : State) (b : Bits)
    (hn : s.reg (35+deg) = ones m) (hj : s.reg j = []) (hr : s.reg (j+1) = [])
    (ht : s.reg (41+deg) = []) :
    RunsTo (copy (35+deg) (j+1) (41+deg)) (buffer deg s b)
      (buffer deg (cursor j s 0 m) b) (13*m+3) := by
  have h := copy_exec (buffer deg s b) (show 35+deg ≠ j+1 by omega)
    (show 35+deg ≠ 41+deg by omega) (by omega)
    (by rw [buffer, State.set_other _ (by omega), ht])
  simp (disch := omega) only [buffer, State.set_other, hn, hr, ones_length, List.append_nil] at h
  rw [State.swap_set _ (show 40+deg ≠ j+1 by omega)] at h
  rw [cursor, ones_zero, s.set_eq hj]
  exact h.within

theorem end_run (hi : j ≤ 38+deg) (m : ℕ) (s : State) (b : Bits)
    (hj : s.reg j = []) (hr : s.reg (j+1) = []) :
    RunsTo (clear j) (buffer deg (cursor j s m 0) b) (buffer deg s b) (2*m+1) := by
  have h := clear_exec (buffer deg (cursor j s m 0) b) j (ones m)
    (by simp (disch := omega) only [buffer, cursor, State.set_other, State.set_here])
  rw [buffer, cursor, ones_zero, State.set_eq _ (show (s.set j (ones m)).reg (j+1) = [] by
    rw [State.set_other _ (by omega), hr]), State.swap_set _ (show 40+deg ≠ j by omega),
    State.set_set, s.set_eq hj, ones_length] at h
  rw [buffer, cursor, ones_zero, State.set_eq _ (show (s.set j (ones m)).reg (j+1) = [] by
    rw [State.set_other _ (by omega), hr])]
  exact h.within

end GI.RAM.First.Stage
