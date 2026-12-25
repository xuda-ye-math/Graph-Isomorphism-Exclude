module

public import GIMachine.Driver.Stack

@[expose] public section

/-!
# One loop for entry, child return and final exit

Every recursive descent reuses the same finite syntax tree. A segment
consists of completed loop iterations. It can be composed before any
remaining iterations and the final test.
-/

namespace GI.RAM.Driver

variable (R : Registers) (B : Code)

def dispatch : Program :=
  .branch (.top R.mode) (.seq (.op (.pop R.mode)) B.enter)
    (.branch (.top R.stack)
      (.seq (.op (.pop R.mode)) (.seq (.op (.pop R.stack)) B.resume))
      (.seq (.op (.pop R.mode)) (.op (.pop R.stack))))

def loop : Program := .loop (.nonempty R.mode) (dispatch R B)

def program : Program :=
  .seq (.op (.push R.stack false)) (.seq (.op (.push R.mode true)) (loop R B))

inductive Segment : State → State → ℕ → Prop where
  | tick {s t n} (test : Test.eval s (.nonempty R.mode) = true)
      (body : RunsTo (dispatch R B) s t n) : Segment s t (1+n)
  | trans {s t u n m} (a : Segment s t n) (b : Segment t u m) : Segment s u (n+m)
  | mono {s t n m} (a : Segment s t n) (le : n ≤ m) : Segment s t m

variable {R B}

theorem Segment.prepend {s t : State} {n : ℕ} (a : Segment R B s t n)
    {u : State} {m : ℕ} (b : RunsTo (loop R B) t u m) :
    RunsTo (loop R B) s u (n+m) := by
  induction a generalizing m with
  | tick test body => exact RunsTo.loop_step test body b
  | trans a b ih jh =>
    rw [Nat.add_assoc]
    exact ih (jh ‹RunsTo _ _ _ m›)
  | mono _ le ih => exact (ih b).mono (Nat.add_le_add_right le _)

theorem Segment.local_run {s t : State} (hm : s.reg R.mode = []) (e : Entry) (tail : Bits)
    {n : ℕ} (he : RunsTo (e.body B) (e.input R s tail) t n) :
    Segment R B (e.active R s tail) t (e.ticks+n) := by
  cases e with
  | start request =>
    have hs := (R.pop_mode s request tail true hm).within.seq he
    have hb : Test.eval (R.start s request tail) (.top R.mode) = true := by
      simp [Test.eval, Registers.start, Registers.flag]
    have hd : RunsTo (dispatch R B) (R.start s request tail) t (1+(1+1+n)) :=
      RunsTo.choose_yes hb hs
    have ht : Test.eval (R.start s request tail) (.nonempty R.mode) = true := by
      simp [Test.eval, Registers.start, Registers.flag]
    exact (Segment.tick ht hd).mono (by simp only [Entry.ticks]; omega)
  | resume reply saved =>
    let w := frame saved ++ tail
    have hs := (R.pop_mode s reply (true :: w) false hm).within.seq
      ((R.pop_stack s reply w true).within.seq he)
    have hb : Test.eval (R.returned s reply (true :: w)) (.top R.mode) = false := by
      simp [Test.eval, Registers.returned, Registers.flag]
    have hd : RunsTo (dispatch R B) (R.returned s reply (true :: w)) t
        (1+(1+(1+1+(1+1+n)))) :=
      RunsTo.choose_no hb (RunsTo.choose_yes (R.test_stack s reply w true) hs)
    have ht : Test.eval (R.returned s reply (true :: w)) (.nonempty R.mode) = true := by
      simp [Test.eval, Registers.returned, Registers.flag]
    exact (Segment.tick ht hd).mono (by simp only [Entry.ticks]; omega)

theorem exit (R : Registers) (B : Code) (s : State) (w tail : Bits) (hm : s.reg R.mode = []) :
    RunsTo (loop R B) (R.returned s w (false :: tail)) (R.state s w tail) 7 := by
  have hb := (R.pop_mode s w (false :: tail) false hm).within.seq
    (R.pop_stack s w tail false).within
  have ht : Test.eval (R.returned s w (false :: tail)) (.top R.mode) = false := by
    simp [Test.eval, Registers.returned, Registers.flag]
  have hd : RunsTo (dispatch R B) (R.returned s w (false :: tail)) (R.state s w tail) 5 :=
    RunsTo.choose_no ht (RunsTo.choose_no (R.test_stack s w tail false) hb)
  exact RunsTo.loop_step (by simp [Test.eval, Registers.returned, Registers.flag]) hd
    ((Executes.loop_stop (by simp [Test.eval,R.state_mode,hm])).within)

theorem wrap (R : Registers) (B : Code) (s : State) (request reply : Bits) {n : ℕ}
    (hm : s.reg R.mode = []) (hs : s.reg R.slot = request)
    (segments : Segment R B (R.start s request (false :: s.reg R.stack))
      (R.returned s reply (false :: s.reg R.stack)) n) :
    RunsTo (program R B) s (s.set R.slot reply) (n+11) := by
  have hi := (Executes.op s (.push R.stack false)).within
  have hj := (Executes.op (s.set R.stack (false :: s.reg R.stack)) (.push R.mode true)).within
  simp only [Op.apply,Op.cost,State.set_other _ R.mode_stack,hm] at hi hj
  have h := segments.prepend (exit R B s reply _ hm)
  rw [R.state_tail,Registers.start,Registers.flag,Registers.state,s.set_eq hs] at h
  exact (hi.seq (hj.seq h)).mono (by omega)

end GI.RAM.Driver
