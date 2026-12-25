module

public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Moving one reply from a transcript to a tape

The transcript uses a marker before every framed reply. The tape holds
the frames alone. Registers 1 and 2 are empty at both boundaries, and
the cost is independent of the two remaining stack lengths.
-/

namespace GI.RAM.QuarticTape

open GI.RAM.Driver

def move (i : ℕ) : Program :=
  .seq (.op (.pop 0))
    (.seq (restore 1 0 2) (.seq (save 1 i 2) (.op (.pop i))))

theorem pop_exec (s : State) (i : ℕ) (b : Bool) (w : Bits) :
    Executes (.op (.pop i)) (s.set i (b :: w)) (s.set i w) 1 := by
  simpa only [Op.apply, Op.cost, State.set_here, List.tail_cons, State.set_set] using
    Executes.op (s.set i (b :: w)) (.pop i)

theorem move_exec {i : ℕ} (hi : 2 < i) (s : State) (h₁ : s.reg 1 = [])
    (h₂ : s.reg 2 = []) (y tail : Bits) :
    Executes (move i) (s.set 0 (true :: (frame y ++ tail)))
      ((s.set i (frame y ++ s.reg i)).set 0 tail) (33*y.length + 21) := by
  have read := restore_exec (s.set 0 (frame y ++ tail)) (show 1 ≠ 0 by decide)
    (show 1 ≠ 2 by decide) (by decide) y tail (by simp [h₁]) (by simp [h₂])
    (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 1 by decide), State.set_set] at read
  have write := save_exec ((s.set 1 y).set 0 tail) (show 1 ≠ i by omega)
    (show 1 ≠ 2 by decide) (by omega) y (by simp) (by simp [h₂])
  rw [State.swap_set _ (show 0 ≠ 1 by decide), State.set_set, State.set_eq _ h₁,
    State.set_other _ (show i ≠ 0 by omega), State.set_other _ (show i ≠ 1 by omega)] at write
  have put := write.seq (pop_exec _ i true _)
  rw [State.swap_set _ (show 0 ≠ i by omega)] at put
  rw [show 33*y.length + 21 =
    1 + 1 + (1 + (16*y.length + 7) + (1 + (17*y.length + 9) + 1)) by omega]
  exact (pop_exec s 0 true _).seq (read.seq put)

end GI.RAM.QuarticTape
