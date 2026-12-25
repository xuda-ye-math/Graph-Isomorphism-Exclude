module

public import GIMachine.First.Stage.Grid
public import GIMachine.First.Stage.Header

@[expose] public section

/-!
# Entering and leaving the stage

The saved context supports all cell calls. The original column header
and the size of the output matrix start the reverse accumulator. It is
transferred to register zero after the traversal.
-/

namespace GI.RAM.First.Stage

open Tables

def loaded (deg : ℕ) (s : State) (u : Bits) (m : ℕ) :=
  ((s.set (34+deg) u).set 0 []).set (35+deg) (ones m)

def prepare (deg : ℕ) (E : Extract) :=
  Program.seq (copy 0 (34+deg) (41+deg)) (.seq (E.code (deg+5))
    (.seq (readUnary 0 (35+deg)) (transfer 0 (40+deg))))

def prepareFee (E : Extract) (l h m : ℕ) :=
  13*l + E.A*(l+1)^E.b + 4*m + 5*h + 10

def restore (deg : ℕ) :=
  Program.seq (transfer (40+deg) 0) (.seq (clear (35+deg)) (clear (34+deg)))

def restoreFee (l m b : ℕ) := 5*b+2*m+2*l+5

variable {p m : ℕ}

theorem prepare_run (deg : ℕ) (E : Extract) (ps : Columns p m) (tail : Bits)
    (s : State) (hs : high (deg+4) s) (h : s.reg 0 = Request.header ps ++ tail) :
    let u := Request.header ps ++ tail
    let b := Request.header ps ++ Codec.nat.put m
    RunsTo (prepare deg E) s (buffer deg (loaded deg s u m) b)
      (prepareFee E u.length b.length m) := by
  let u := Request.header ps ++ tail
  let b := Request.header ps ++ Codec.nat.put m
  let t := s.set (34+deg) u
  have a := copy_exec s (show 0 ≠ 34+deg by omega) (show 0 ≠ 41+deg by omega)
    (by omega) (hs _ (by omega))
  rw [h, hs (34+deg) (by omega), List.append_nil] at a
  have free : high (deg+5) t := by
    intro j hj
    rw [show t = _ from rfl, State.set_other _ (by omega)]
    exact hs _ (by omega)
  have e := E.run (deg+5) ps tail t free (by rw [show t = _ from rfl,
    State.set_other _ (by omega), h])
  have r := readUnary_exec (t.set 0 (Codec.nat.put m ++ b)) (show 0 ≠ 35+deg by omega)
    m b (State.set_here ..)
  rw [State.set_set, State.set_other _ (by omega), free (35+deg) (by omega), List.append_nil] at r
  have mv := transfer_exec ((t.set 0 b).set (35+deg) (ones m)) (show 0 ≠ 40+deg by omega)
    b (by rw [State.set_other _ (by omega), State.set_here])
  rw [State.swap_set _ (show 35+deg ≠ 0 by omega), State.set_set,
    State.set_other _ (by omega), State.set_other _ (by omega), free (40+deg) (by omega),
    List.append_nil] at mv
  refine (a.within.seq (e.seq (r.seq mv).within)).mono ?_
  unfold prepareFee b
  omega

theorem restore_run (deg : ℕ) (s : State) (u b : Bits) (m : ℕ) (hs : high (deg+4) s) :
    RunsTo (restore deg) (buffer deg (loaded deg s u m) b) (s.set 0 b)
      (restoreFee u.length m b.length) := by
  have mv := transfer_exec (buffer deg (loaded deg s u m) b) (show 40+deg ≠ 0 by omega)
    b.reverse (State.set_here ..)
  rw [buffer, State.set_set, State.set_eq _ (show (loaded deg s u m).reg (40+deg) = [] by
    simp (disch := omega) only [loaded, State.set_other, hs _ (show 30+(deg+4) ≤ 40+deg by omega)]),
    List.reverse_reverse, List.length_reverse, loaded, State.set_other _ (by omega),
    State.set_other _ (by omega), State.set_here, List.append_nil,
    State.swap_set _ (show 35+deg ≠ 0 by omega), State.set_set] at mv
  have count := clear_exec (((s.set (34+deg) u).set 0 b).set (35+deg) (ones m)) (35+deg)
    (ones m) (State.set_here ..)
  rw [State.set_set, State.set_eq _ (show ((s.set (34+deg) u).set 0 b).reg (35+deg) = [] by
    rw [State.set_other _ (by omega), State.set_other _ (by omega)]; exact hs _ (by omega)),
    ones_length] at count
  have ctx := clear_exec ((s.set (34+deg) u).set 0 b) (34+deg) u
    (by rw [State.set_other _ (by omega), State.set_here])
  rw [State.swap_set _ (show 0 ≠ 34+deg by omega), State.set_set,
    s.set_eq (hs (34+deg) (by omega))] at ctx
  exact (mv.seq (count.seq ctx)).within.mono (by unfold restoreFee; omega)

end GI.RAM.First.Stage
