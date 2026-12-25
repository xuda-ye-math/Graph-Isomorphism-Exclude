module

public import GIMachine.First.Listed.Pop

@[expose] public section

/-!
# Pending packets and completed answers

The two stacks share the length-delimited driver frame format. The
next packet comes from the pending stack. After each orbit computation
the corresponding answer is pushed on the other stack, so the last
orbit visited will be the first operand consumed by the right fold.
-/

namespace GI.RAM.First.Affine.Upper

variable (b : ℕ)

def queued (s : State) (pending answers : Bits) :=
  (s.set (31+b) answers).set (32+b) pending

def read := Driver.restore 0 (32+b) 1

def write := Program.seq (Driver.save 0 (31+b) 1) (.op (.pop (31+b)))

def test := Test.nonempty (32+b)

variable (s : State) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])

theorem queued_reg {i : ℕ} (hi : i ≠ 31+b) (hj : i ≠ 32+b) (xs ys : Bits) :
    (queued b s xs ys).reg i = s.reg i := by
  rw [queued, State.set_other _ hj, State.set_other _ hi]

theorem more (x xs ys : Bits) :
    (test b).eval (queued b s (Driver.frame x ++ xs) ys) = true := by
  simp only [test, Test.eval, queued, State.set_here, Listed.frame_test]
  rfl

theorem done (ys : Bits) : (test b).eval (queued b s [] ys) = false := by
  simp only [test, Test.eval, queued, State.set_here]
  rfl

include h₀ h₁ in
theorem read_run (x xs ys : Bits) :
    RunsTo (read b) (queued b s (Driver.frame x ++ xs) ys)
      ((queued b s xs ys).set 0 x) (16*x.length+7) := by
  have e := Driver.restore_exec (queued b s (Driver.frame x ++ xs) ys)
    (show 0 ≠ 32+b by omega) (show 0 ≠ 1 by decide) (by omega) x xs
    ((queued_reg b s (by omega) (by omega) _ _).trans h₀)
    ((queued_reg b s (by omega) (by omega) _ _).trans h₁) (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 32+b by omega), queued, State.set_set] at e
  exact e.within

include h₀ h₁ in
theorem write_run (y xs ys : Bits) :
    RunsTo (write b) ((queued b s xs ys).set 0 y)
      (queued b s xs (Driver.frame y ++ ys)) (17*y.length+11) := by
  have e := Driver.save_exec ((queued b s xs ys).set 0 y)
    (show 0 ≠ 31+b by omega) (show 0 ≠ 1 by decide) (by omega) y
    (State.set_here ..) ((State.set_other _ (show 1 ≠ 0 by decide) _).trans
      ((queued_reg b s (by omega) (by omega) _ _).trans h₁))
  rw [State.set_set, State.set_eq _ ((queued_reg b s (by omega) (by omega) _ _).trans h₀),
    State.set_other _ (show 31+b ≠ 0 by omega), queued, State.set_other _ (show 31+b ≠ 32+b by omega),
    State.set_here, State.swap_set _ (show 32+b ≠ 31+b by omega), State.set_set] at e
  have run := e.seq (Executes.op _ (.pop (31+b)))
  simp only [Op.apply, Op.cost, State.set_other _ (show 31+b ≠ 32+b by omega),
    State.set_here, List.tail_cons] at run
  rw [State.swap_set _ (show 32+b ≠ 31+b by omega), State.set_set] at run
  exact run.within.mono (by omega)

end GI.RAM.First.Affine.Upper
