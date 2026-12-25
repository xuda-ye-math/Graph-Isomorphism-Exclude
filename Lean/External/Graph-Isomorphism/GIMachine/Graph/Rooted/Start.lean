module

public import GIMachine.Graph.Rooted.Frame
public import GIMachine.Graph.Rooted.Seed.Valid

@[expose] public section

/-!
# Initialization and cleanup of a trial

The number of rounds is read from the precomputed source profile.
The initial data use the same record format as a response whose
second domain is empty.
-/

namespace GI.RAM.Rooted

open Formula GI.Graph.Rooted

def turns (s : State) := field (s.reg 24) (s.reg 9).length

def beginTrial (s : State) : State :=
  let m := Pair.start (order s) (left s) (right s)
  frame s m 0 (Pair.initial (viewAt s m) (left s) (order s + right s)) (turns s)

theorem begin_command {deg : ℕ} (hd : 40 ≤ deg) : Implements deg beginTrial := by
  have a := erase hd (i := 33) (by unfold visible; decide)
  have b := write hd (i := 31) (by unfold visible; decide)
    (Pair.start_word order_num left_num right_num)
  have c := write hd (i := 32) (by unfold visible; decide)
    (Pair.initial_word current_computable left_num (order_num.add right_num))
  have d := write hd (i := 36) (by unfold visible; decide)
    ((read (i := 24) (by unfold visible; decide)).field
      (read (i := 9) (by unfold visible; decide)).length).ones
  exact ((a.thenDo b).thenDo c).thenDo d

theorem halt_frame {s : State} (hm : s.reg 31 = []) (hd : s.reg 32 = []) (hx : s.reg 33 = [])
    (hj : s.reg 36 = []) (m data : Bits) (x : ℕ) :
    halt (frame s m x data 0) = ((s.set 35 []).set 34 []).set 0
      (Pair.finish (order s) (left s) (viewAt s m)
        (firstTable (viewAt s m).oldDomain.size x data)) := by
  have e : buffer (frame s m x data 0) = firstTable (viewAt s m).oldDomain.size x data := by
    unfold buffer
    rw [show ((frame s m x data 0).reg 33).length = x from ones_length x]
    rfl
  rw [halt,finishCall,e,frame_slot]
  rw [frame_release (by simp [hm]) (by simp [hd]) (by simp [hx]) (by simp [hj]),
    State.swap_set _ (show 0 ≠ 35 by decide),State.swap_set _ (show 0 ≠ 34 by decide)]
  rfl

end GI.RAM.Rooted
