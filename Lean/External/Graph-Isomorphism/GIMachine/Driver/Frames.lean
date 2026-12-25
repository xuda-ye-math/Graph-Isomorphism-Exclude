module

public import GIMachine.Driver.Move
public import GIMachine.Driver.Stack

@[expose] public section

/-!
# Saving and restoring arbitrary continuation words

Register i holds the saved word, j is the driver stack and k is scratch.
The save program writes the true marker. On return the dispatcher has
already consumed that marker, so restore begins at the length field.
-/

namespace GI.RAM.Driver

def save (i j k : ℕ) : Program :=
  .seq (transfer i k)
    (.seq (record k j i) (.seq (prependUnary i j) (.op (.push j true))))

def restore (i j k : ℕ) : Program :=
  .seq (readUnary j i) (.seq (consume j k i) (transfer k i))

variable {i j k : ℕ} (s : State) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include hij hik hjk

theorem save_exec (w : Bits) (hi : s.reg i = w) (hk : s.reg k = []) :
    Executes (save i j k) s ((s.set i []).set j (true :: (frame w ++ s.reg j)))
      (17*w.length+9) := by
  have ht := transfer_exec s hik w hi
  rw [hk,List.append_nil] at ht
  have hr := record_exec ((s.set i []).set k w.reverse) hjk.symm hik.symm hij.symm
    w.reverse (State.set_here ..)
  simp only [List.reverse_reverse,List.length_reverse,State.set_other _ hjk,
    State.set_other _ hij.symm,State.set_other _ hik,State.set_here,List.append_nil,
    State.set_set,State.swap_set _ hjk.symm,State.swap_set _ hik.symm,
    State.swap_set _ hij.symm] at hr
  have hu := prependUnary_exec _ hij w.length (show
    ((s.set i (ones w.length)).set j (w ++ s.reg j)).reg i = ones w.length from by simp [hij])
  have he := hr
  rw [State.set_eq _ (show ((s.set i (ones w.length)).set j (w ++ s.reg j)).reg k = []
    from by simp [hjk.symm,hik.symm,hk])] at he
  have hp := ht.seq (he.seq (hu.seq (Executes.op _ (.push j true))))
  simp only [Op.cost,Op.apply,State.set_here,State.set_set,State.swap_set _ hij.symm] at hp
  rw [frame_word,List.append_assoc,
    show 17*w.length+9 = 1+(5*w.length+1)+(1+(7*w.length+1)+(1+(5*w.length+3)+1)) by omega]
  exact hp

theorem restore_exec (w tail : Bits) (hi : s.reg i = []) (hk : s.reg k = [])
    (hj : s.reg j = frame w ++ tail) :
    Executes (restore i j k) s ((s.set i w).set j tail) (16*w.length+7) := by
  rw [frame_word,List.append_assoc] at hj
  have hu := readUnary_exec s hij.symm _ _ hj
  rw [hi,List.append_nil,State.swap_set _ hij.symm] at hu
  have hc := consume_exec ((s.set j (w ++ tail)).set i (ones w.length))
    hjk hij.symm hik.symm w tail (by simp [hij.symm]) (State.set_here ..)
  simp only [State.set_other _ hik.symm,State.set_other _ hjk.symm,hk,List.append_nil,
    State.swap_set _ hik.symm,State.swap_set _ hij.symm,
    State.set_set] at hc
  have ht := transfer_exec (((s.set i []).set j tail).set k w.reverse) hik.symm w.reverse
    (State.set_here ..)
  have he := hu.seq (hc.seq ht)
  simp only [List.reverse_reverse,List.length_reverse,State.set_other _ hik,State.set_other _ hij,
    State.set_here,List.append_nil,State.set_set,State.swap_set _ hik.symm,
    State.swap_set _ hij.symm] at he
  rw [State.set_eq _ (show ((s.set i w).set j tail).reg k = []
    from by simp [hjk.symm,hik.symm,hk])] at he
  rw [show 16*w.length+7 = 1+(4*w.length+3)+(1+(7*w.length+1)+(5*w.length+1)) by omega]
  exact he

end GI.RAM.Driver
