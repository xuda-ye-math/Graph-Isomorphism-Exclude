module

public import GIMachine.Stack

@[expose] public section

/-!
# Copying without an uncharged word operation

A three-stack program restores its source, appends the new data in front of
the old destination, empties its scratch register, and preserves all memory.
-/

namespace GI.RAM

variable {i j k : Nat}

/-- Pop one bit and push the same bit to each destination. -/
def splitTop (i j k : Nat) : Program :=
  .seq (pushTop i j) (.seq (pushTop i k) (.op (.pop i)))

theorem splitTop_exec (s : State) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {b : Bool} {w : Bits} (hi : s.reg i = b :: w) :
    Executes (splitTop i j k) s
      (((s.set j (b :: s.reg j)).set k (b :: s.reg k)).set i w) 7 := by
  let t := s.set j (b :: s.reg j)
  let u := t.set k (b :: s.reg k)
  have hit : t.reg i = b :: w := by simp [t, hij, hi]
  have hu : Executes (pushTop i k) t u 2 := by
    simpa [u, t, hjk.symm] using pushTop_exec hit k
  have hp : Executes (.op (.pop i)) u (u.set i w) 1 := by
    simpa [u, Op.apply, Op.cost, hik, hit] using Executes.op u (.pop i)
  exact (pushTop_exec hi j).seq (hu.seq hp)

def distribute (i j k : Nat) : Program :=
  .loop (.nonempty i) (splitTop i j k)

theorem distribute_exec (s : State) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (w : Bits) (hi : s.reg i = w) :
    Executes (distribute i j k) s
      (((s.set i []).set j (w.reverse ++ s.reg j)).set k (w.reverse ++ s.reg k))
      (8 * w.length + 1) := by
  induction w generalizing s with
  | nil =>
    rw [s.set_eq hi]
    simp only [List.reverse_nil, List.nil_append, State.set_id]
    exact .loop_stop (by simp [Test.eval, hi])
  | cons b w ih =>
    have h := Executes.loop_step (b := .nonempty i) (by simp [Test.eval, hi])
      (splitTop_exec s hij hik hjk hi) (ih _ (State.set_here ..))
    simp only [State.set_set, State.set_here, State.swap_set _ hij.symm,
      State.swap_set _ hik.symm, State.swap_set _ hjk.symm, State.set_other _ hjk] at h
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.length_cons, show 8 * (w.length + 1) + 1 = 1 + 7 + (8 * w.length + 1) by omega]
    exact h

def copy (i j scratch : Nat) : Program :=
  .seq (transfer i scratch) (distribute scratch i j)

theorem copy_exec (s : State) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (empty : s.reg k = []) :
    Executes (copy i j k) s (s.set j (s.reg i ++ s.reg j))
      (13 * (s.reg i).length + 3) := by
  have h := (transfer_exec s hik _ rfl).seq
    (distribute_exec _ hik.symm hjk.symm hij _ (State.set_here ..))
  simp only [empty, List.append_nil, List.reverse_reverse, List.length_reverse,
    State.set_other _ hik, State.set_other _ hjk, State.set_other _ hij.symm,
    State.set_here, State.set_set, State.swap_set _ hik.symm, State.set_id] at h
  rw [show 13 * (s.reg i).length + 3 =
    1 + (5 * (s.reg i).length + 1) + (8 * (s.reg i).length + 1) by omega]
  simpa only [copy, s.set_eq empty, State.set_id] using h

theorem copy_input (input : Bits) :
    RunsIn (copy 0 1 2) input input (15 * input.length + 3) := by
  have h := copy_exec (State.initial input) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) rfl
  refine ⟨_, _, h.halts, ?_, ?_⟩
  · simp [State.initial]
  · simp only [State.initial, ↓reduceIte]
    omega

end GI.RAM
