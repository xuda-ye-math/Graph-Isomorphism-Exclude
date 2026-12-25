module

public import Isomorphism.First.Alternative.Candidate.Source.Path

@[expose] public section

/-!
# Executing the loop guard

The loop polls the stop register before each iteration. A clean
iteration may prepend its work to any execution of the same loop.
This uses the continuation semantics even when that execution ends
at an interruption, without assuming a split of its price.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

variable {b : Test} {p q : Program} {n m i : ℕ} {s t u : State}

theorem unseq {k : List Program} (h : Halts ⟨(.seq p q)::k,s⟩ n t) :
    ∃ j, n = 1+j ∧ Halts ⟨p::q::k,s⟩ j t := by
  cases h with
  | next eq tail =>
    simp only [step,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl⟩
    exact ⟨_,rfl,tail⟩

theorem cycle_step (clean : s.reg i = []) (test : b.eval s = true)
    (body : Executes p s t n) (tail : Executes (cycle i b p) t u m) :
    Executes (cycle i b p) s u (2+n+m) := by
  intro k v l h
  obtain ⟨j,hj,hj'⟩ := unseq (tail h)
  have hb := (Executes.choose_yes (q := .op (.push i false)) test body) hj'
  rw [show 2+n+m+l = 1+(1+(1+n+j)) by omega]
  exact .next rfl (.next (by simp [step,Test.eval,clean]) hb)

theorem cycle_stop (clean : s.reg i = []) (test : b.eval s = false) :
    Executes (cycle i b p) s s 7 := by
  let t := s.set i [false]
  have push : Executes (.op (.push i false)) s t 1 := by
    simpa only [Op.cost,Op.apply,clean] using Executes.op s (.push i false)
  have pop : Executes (.op (.pop i)) t s 1 := by
    simpa only [Op.cost,Op.apply,t,State.set_here,List.tail_cons,State.set_set,State.set_eq _ clean]
      using Executes.op t (.pop i)
  have exit : Test.eval t (.empty i) = false := by simp [Test.eval,t]
  have low : Test.eval t (.top i) = false := by simp [Test.eval,t]
  have start : Test.eval s (.empty i) = true := by simp [Test.eval,clean]
  exact (Executes.loop_step start (Executes.choose_no test push)
    (.loop_stop exit)).seq (.choose_no low pop)

theorem cycle_paused (h : s.reg i = [true]) :
    Executes (cycle i b p) s s 4 := by
  have exit : Test.eval s (.empty i) = false := by simp [Test.eval,h]
  have high : Test.eval s (.top i) = true := by simp [Test.eval,h]
  exact (Executes.loop_stop exit).seq (.choose_yes high (.skip _))

variable {X E : Type*} {C : Channel X E} {a z : Stores E}

theorem cycle_leads (clean : C.Good a) (test : ∀ e, b.eval (a e) = true)
    (body : Batch p a z n) :
    Leads (cycle C.stop b p) a (cycle C.stop b p) z (2+n) := by
  intro w j tail e
  obtain ⟨_,hb,bb⟩ := body e
  obtain ⟨_,ht,bt⟩ := tail e
  exact ⟨_,cycle_step (clean e) (test e) hb ht,by omega⟩

theorem paused_batch (C : Channel X E) (x : X) (w : Bits) :
    Batch (cycle C.stop b p) (C.pause x w) (C.pause x w) 4 :=
  fun _ => (cycle_paused (State.set_here ..)).within

end GI.Graph.FirstPlans.Alternative.Candidate.Source
