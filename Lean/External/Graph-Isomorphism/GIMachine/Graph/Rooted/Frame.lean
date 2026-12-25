module

public import GIMachine.Graph.Rooted.Commands

@[expose] public section

/-!
# Restoring the caller between layers

A frame holds the current vertex mask, the second degree and both columns
of the last reply, and a decreasing unary counter. The payload register
does not belong to the frame. It is cleared after every successful step.
-/

namespace GI.RAM.Rooted

open Formula GI.Graph.Rooted

def frame (s : State) (m : Bits) (x : ℕ) (data : Bits) (j : ℕ) : State :=
  (((s.set 33 (ones x)).set 31 m).set 32 data).set 36 (ones j)

def release (s : State) : State := (((s.set 36 []).set 32 []).set 31 []).set 33 []

def advance (s : State) : State :=
  let p := current s
  (frame s (Pair.advance p) (p.fresh.size*p.fresh.size) (s.reg 0) ((s.reg 36).length-1)).set 0 []

def halt (s : State) : State := ((release (finishCall s)).set 35 []).set 34 []

variable {deg n x j : ℕ} {s : State} {m data : Bits}

theorem advance_command (hd : 40 ≤ deg) : Implements deg advance := by
  have a := current_computable.fresh.size
  have one := write hd (i := 33) (by unfold visible; decide) (a.mul a).ones
  have two := write hd (i := 31) (by unfold visible; decide) (Pair.advance_word current_computable)
  have three := write hd (i := 32) (by unfold visible; decide)
    (read (i := 0) (by unfold visible; decide))
  have four := write hd (i := 36) (by unfold visible; decide)
    ((read (i := 36) (by unfold visible; decide)).length.sub (Num.const _ 1)).ones
  have five := erase hd (i := 0) (by unfold visible; decide)
  exact (((one.thenDo two).thenDo three).thenDo four).thenDo five

theorem halt_command (hd : 40 ≤ deg) : Implements deg halt := by
  have a := finish_command hd
  have b := a.thenDo (erase hd (i := 36) (by unfold visible; decide))
  have c := b.thenDo (erase hd (i := 32) (by unfold visible; decide))
  have d := c.thenDo (erase hd (i := 31) (by unfold visible; decide))
  have e := d.thenDo (erase hd (i := 33) (by unfold visible; decide))
  have f := e.thenDo (erase hd (i := 35) (by unfold visible; decide))
  exact f.thenDo (erase hd (i := 34) (by unfold visible; decide))

theorem frame_ready (hd : 40 ≤ deg) (h : Ready deg n s)
    (hm : m.length ≤ n) (hx : x ≤ n) (hu : data.length ≤ n) (hj : j ≤ n) :
    Ready deg n (frame s m x data j) := by
  unfold frame
  apply Ready.set _ (by omega) (by simpa using hj)
  apply Ready.set _ (by omega) hu
  apply Ready.set _ (by omega) hm
  exact h.set (by omega) (by simpa using hx)

theorem frame_slot (s : State) (m data v : Bits) (x j : ℕ) :
    (frame s m x data j).set 0 v = frame (s.set 0 v) m x data j := by
  simp only [frame,State.swap_set _ (show 36 ≠ 0 by decide),
    State.swap_set _ (show 32 ≠ 0 by decide),State.swap_set _ (show 31 ≠ 0 by decide),
    State.swap_set _ (show 33 ≠ 0 by decide)]

theorem frame_replace (s : State) (m data m' data' : Bits) (x j x' j' : ℕ) :
    frame (frame s m x data j) m' x' data' j' = frame s m' x' data' j' := by
  simp only [frame,State.swap_set _ (show 36 ≠ 33 by decide),
    State.swap_set _ (show 36 ≠ 31 by decide),State.swap_set _ (show 36 ≠ 32 by decide),
    State.swap_set _ (show 32 ≠ 33 by decide),State.swap_set _ (show 32 ≠ 31 by decide),
    State.swap_set _ (show 31 ≠ 33 by decide),State.set_set]

theorem frame_release (hm : s.reg 31 = []) (hd : s.reg 32 = []) (hx : s.reg 33 = [])
    (hj : s.reg 36 = []) :
    release (frame s m x data j) = s := by
  unfold release frame
  rw [State.set_set, State.set_eq _ (i := 36) (by simp [hj]),State.set_set,State.set_eq _ (i := 32) (by simp [hd]),
    State.set_set,State.set_eq _ (i := 31) (by simp [hm]),State.set_set,s.set_eq hx]

def viewAt (s : State) (m : Bits) : Picture :=
  Pair.picture (order s) (s.reg 34) (s.reg 35) m

theorem first_frame (s : State) (m data : Bits) (x j : ℕ) :
    firstCall (frame s m x data j) =
      (frame s m x data j).set 0 (askEqual (viewAt s m) x data) := by
  have e : ((frame s m x data j).reg 33).length = x := ones_length x
  rw [firstCall,e]
  rfl

theorem second_frame (s : State) (m data v : Bits) (x j : ℕ) :
    secondCall ((frame s m x data j).set 0 v) =
      (frame s m x data j).set 0 (askColor (viewAt s m) v) := by
  rw [secondCall, State.set_set]
  rfl

theorem third_frame (s : State) (m data v : Bits) (x j : ℕ) :
    thirdCall ((frame s m x data j).set 0 v) =
      (frame s m x data j).set 0 (askEdge (viewAt s m) v) := by
  rw [thirdCall, State.set_set]
  rfl

theorem advance_frame (h : s.reg 0 = []) (m data v : Bits) (x j : ℕ) :
    advance ((frame s m x data (j+1)).set 0 v) =
      frame s (Pair.advance (viewAt s m)) ((viewAt s m).fresh.size*(viewAt s m).fresh.size) v j := by
  have e : (((frame s m x data (j+1)).set 0 v).reg 36).length = j+1 := ones_length _
  simp only [advance,e,Nat.add_sub_cancel,State.set_here]
  simp only [frame_slot,State.set_set,s.set_eq h,
    frame_replace]
  rfl

end GI.RAM.Rooted
