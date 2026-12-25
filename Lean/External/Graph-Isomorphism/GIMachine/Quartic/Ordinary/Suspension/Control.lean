module

public import GIMachine.Quartic.Ordinary.Suspension.Frames

@[expose] public section

/-!
# Dispatch for a suspended ordinary query

A source pause distinguishes a recursive descent from a tape read.
Without a pause the source has returned an answer, so the controller
either restores a continuation or emits a final reply. An empty tape
during an external request emits the request itself with the other tag.
-/

namespace GI.RAM.QuarticSuspension

open GI.RAM.Driver

namespace Steps

def external (k : ℕ) : Program :=
  .branch (.nonempty (32+k)) (answer k) (exit k true)

def action (k : ℕ) : Program :=
  .branch (.top 0)
    (.seq (.op (.pop 0)) (save (34+k) (33+k) (38+k)))
    (.seq (.op (.pop 0)) (external k))

def returned (k : ℕ) : Program :=
  .branch (.nonempty (33+k)) (unwind k) (exit k false)

def react (k : ℕ) : Program :=
  .branch (.nonempty (35+k))
    (.seq (.op (.pop (35+k))) (action k)) (returned k)

variable {k n : ℕ} {s t : State} (hs : Quiet k s) {tape stack x y w : Bits}
include hs

theorem request (a : Executes (action k) (saved k s tape stack x w) t n) :
    Executes (react k) (paused k s tape stack x w) t (1+(1+1+n)) :=
  .choose_yes (by simp [Test.eval,paused]) ((dismiss tape stack x w hs _ (by omega)).seq a)

theorem ask (a : Executes (external k) (saved k s tape stack x w) t n) :
    Executes (react k) (paused k s tape stack (false :: x) w) t (1+(1+1+(1+(1+1+n)))) :=
  request hs (.choose_no (by simp [Test.eval,get_word]) ((pop tape stack x w k s false).seq a))

theorem done (a : Executes (returned k) (initial k s tape stack y) t n) :
    Executes (react k) (initial k s tape stack y) t (1+n) :=
  .choose_no (by rw [Test.eval,free tape stack y hs _ (by omega)]; rfl) a

theorem descend (tape stack x w : Bits) :
    RunsTo (react k) (paused k s tape stack (true :: x) w)
      (initial k s tape (push w stack) x) (64*(1+w.length)) := by
  have a := (pop tape stack x w k s true).seq (descend_exec hs tape stack x w)
  have b := request hs (tape := tape) (stack := stack) (x := true :: x) (w := w)
    (.choose_yes (by simp [Test.eval,get_word]) a)
  exact b.within.mono (by omega)

theorem consume (tape stack x y w : Bits) :
    RunsTo (react k) (paused k s (frame y ++ tape) stack (false :: x) w)
      (resumed k s tape stack y w) (64*(1+x.length+y.length)) := by
  have test : Test.eval (saved k s (frame y ++ tape) stack x w) (.nonempty (32+k)) = true := by
    rw [Test.eval,get_tape]
    cases h : frame y with
    | nil =>
      have f := frame_length y
      rw [h,List.length_nil] at f
      omega
    | cons => rfl
  have a := ask hs (tape := frame y ++ tape) (stack := stack) (x := x) (w := w)
    (.choose_yes test (answer_exec hs tape stack x y w))
  exact a.within.mono (by omega)

theorem interrupt (stack x w : Bits) :
    RunsTo (react k) (paused k s [] stack (false :: x) w)
      (stopped k s [] stack (true :: x) w) 64 := by
  have a := ask hs (tape := []) (stack := stack) (x := x) (w := w)
    (.choose_no (by simp [Test.eval,get_tape]) (exit_exec [] stack x w hs true))
  exact a.within.mono (by omega)

theorem back (tape stack y w : Bits) :
    RunsTo (react k) (initial k s tape (push w stack) y)
      (resumed k s tape stack y w) (64*(1+w.length)) := by
  have a := done hs (tape := tape) (stack := push w stack) (y := y)
    (.choose_yes (by simp [Test.eval,get_stack,push]) (unwind_exec hs tape stack y w))
  exact a.within.mono (by omega)

theorem finish (tape y : Bits) :
    RunsTo (react k) (initial k s tape [] y)
      (stopped k s tape [] (false :: y) []) 64 := by
  have r := exit_exec tape [] y [] hs false
  rw [empty tape [] y hs] at r
  have a := done hs (tape := tape) (stack := []) (y := y)
    (.choose_no (by simp [Test.eval,get_stack]) r)
  exact a.within.mono (by omega)

end Steps

def control (k : ℕ) : Control k where
  react := Steps.react k
  cleanup := Steps.cleanup k
  descend _ hs := Steps.descend hs
  consume _ hs := Steps.consume hs
  interrupt _ hs := Steps.interrupt hs
  back _ hs := Steps.back hs
  finish _ hs := Steps.finish hs
  clean _ hs := Steps.cleanup_run hs

end GI.RAM.QuarticSuspension

