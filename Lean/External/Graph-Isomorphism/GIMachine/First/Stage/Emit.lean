module

public import GIMachine.First.Stage.Traverse

@[expose] public section

/-!
# Sending an ordered pair and storing its answer

Both indices precede the saved context on register zero. An answer is
consumed by the reverse accumulator in one transfer. Each row is
prefixed with the same dimension field as the outer matrix.
-/

namespace GI.RAM.First.Stage

def prefixIndex (deg r : ℕ) :=
  Program.seq (.op (.push 0 false)) (copy r 0 (41+deg))

def send (deg : ℕ) :=
  Program.seq (copy (34+deg) 0 (41+deg))
    (.seq (prefixIndex deg (38+deg)) (prefixIndex deg (36+deg)))

def emitSize (deg : ℕ) :=
  Program.seq (copy (35+deg) (40+deg) (41+deg)) (.op (.push (40+deg) false))

variable {deg r : ℕ}

theorem prefixIndex_run (hr : 0 < r) (hr' : r < 41+deg) (s : State) (i : ℕ)
    (hi : s.reg r = ones i) (ht : s.reg (41+deg) = []) :
    RunsTo (prefixIndex deg r) s (s.set 0 (Codec.nat.put i ++ s.reg 0)) (13*i+5) := by
  have h := (Executes.op s (.push 0 false)).seq
    (copy_exec _ hr.ne' hr'.ne (by omega)
      (by rw [Op.apply, State.set_other _ (by omega), ht]))
  simp (disch := omega) only [Op.apply, Op.cost, State.set_other, State.set_here,
    State.set_set, hi, ones_length] at h
  rw [wire_unary]
  exact h.within.mono (by omega)

theorem send_run (s : State) (u : Bits) (i j : ℕ) (h₀ : s.reg 0 = [])
    (hc : s.reg (34+deg) = u) (hi : s.reg (36+deg) = ones i)
    (hj : s.reg (38+deg) = ones j) (ht : s.reg (41+deg) = []) :
    RunsTo (send deg) s (s.set 0 (Codec.nat.put i ++ (Codec.nat.put j ++ u)))
      (13*u.length+13*i+13*j+15) := by
  have a := copy_exec s (show 34+deg ≠ 0 by omega) (show 34+deg ≠ 41+deg by omega)
    (by omega) ht
  rw [hc, h₀, List.append_nil] at a
  have b := prefixIndex_run (deg := deg) (r := 38+deg) (by omega) (by omega) (s.set 0 u) j
    (by simp (disch := omega) only [State.set_other, hj])
    (by simp (disch := omega) only [State.set_other, ht])
  rw [State.set_here, State.set_set] at b
  have c := prefixIndex_run (deg := deg) (r := 36+deg) (by omega) (by omega)
    (s.set 0 (Codec.nat.put j ++ u)) i (by simp (disch := omega) only [State.set_other, hi])
    (by simp (disch := omega) only [State.set_other, ht])
  rw [State.set_here, State.set_set] at c
  exact (a.within.seq (b.seq c)).mono (by omega)

theorem emitSize_run (s : State) (b : Bits) (m : ℕ)
    (hm : s.reg (35+deg) = ones m) (ht : s.reg (41+deg) = []) :
    RunsTo (emitSize deg) (buffer deg s b) (buffer deg s (b ++ Codec.nat.put m))
      (13*m+5) := by
  have h := (copy_exec (buffer deg s b) (show 35+deg ≠ 40+deg by omega)
    (show 35+deg ≠ 41+deg by omega) (by omega)
    (by simp (disch := omega) only [buffer, State.set_other, ht])).seq
      (Executes.op _ (.push (40+deg) false))
  simp (disch := omega) only [buffer, State.set_other, State.set_here, State.set_set,
    Op.apply, Op.cost, hm, ones_length] at h
  unfold buffer
  rw [show Codec.nat.put m = ones m ++ [false] from rfl, List.reverse_append,
    List.reverse_append, ones_reverse, List.append_assoc]
  exact h.within.mono (by omega)

theorem emit_run (deg : ℕ) (s : State) (b v : Bits) (h₀ : s.reg 0 = []) :
    RunsTo (transfer 0 (40+deg)) ((buffer deg s b).set 0 v)
      (buffer deg s (b ++ v)) (5*v.length+1) := by
  have h := transfer_exec ((buffer deg s b).set 0 v) (show 0 ≠ 40+deg by omega) v
    (State.set_here ..)
  rw [State.set_set, State.set_eq _ (show (buffer deg s b).reg 0 = [] by
    rw [buffer, State.set_other _ (by omega), h₀]), State.set_other _ (by omega),
    buffer, State.set_here, State.set_set] at h
  unfold buffer
  rw [List.reverse_append]
  exact h.within

end GI.RAM.First.Stage
