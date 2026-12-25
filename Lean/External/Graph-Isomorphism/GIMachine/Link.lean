module

public import GIMachine.Execution
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-!
# Linking a finite caller to a finite subroutine

The source language has one call site instruction, with no semantic
arguments. The typed request decorating a derivation is proof information.
The linker replaces every call by the same fixed bit program.
-/

namespace GI.RAM

inductive Block
  | basic (program : Program)
  | call
  | seq (a b : Block)
  | branch (test : Test) (yes no : Block)
  | loop (test : Test) (body : Block)

namespace Block

def link (sub : Program) : Block → Program
  | .basic p => p
  | .call => sub
  | .seq a b => .seq (a.link sub) (b.link sub)
  | .branch test yes no => .branch test (yes.link sub) (no.link sub)
  | .loop test body => .loop test (body.link sub)

/-- The local work excludes the time spent inside calls. The log is ordered,
including all occurrences, and is never available to the executing program. -/
inductive Eval {Q : Type*} (port : Q → State → State → Prop) :
    Block → State → State → Nat → List Q → Prop
  | basic {p s t n} (h : Executes p s t n) : Eval port (.basic p) s t n []
  | call {q s t} (h : port q s t) : Eval port .call s t 0 [q]
  | seq {a b s t u n m l r}
      (ha : Eval port a s t n l) (hb : Eval port b t u m r) :
      Eval port (.seq a b) s u (1 + n + m) (l ++ r)
  | branch {test : Test} {a b s t n l}
      (h : Eval port (if test.eval s then a else b) s t n l) :
      Eval port (.branch test a b) s t (1 + n) l
  | stop {test : Test} {body s} (h : test.eval s = false) :
      Eval port (.loop test body) s s 1 []
  | step {test : Test} {body s t u n m l r} (h : test.eval s = true)
      (hb : Eval port body s t n l) (ht : Eval port (.loop test body) t u m r) :
      Eval port (.loop test body) s u (1 + n + m) (l ++ r)

/-- A service must actually run on each permitted input state and reach
the specified post-state, including all caller-owned memory. -/
def Implements {Q : Type*} (sub : Program) (port : Q → State → State → Prop)
    (price : Q → Nat) : Prop :=
  ∀ q s t, port q s t → ∃ n, Executes sub s t n ∧ n ≤ price q

variable {Q : Type*} {port : Q → State → State → Prop} {fee : Q → Nat}
    {p : Program} {b : Block} {s t : State} {n : Nat} {l : List Q}

theorem Eval.realize (h : Eval port b s t n l) (service : Implements p port fee) :
    ∃ m, Executes (b.link p) s t m ∧ m ≤ n + (l.map fee).sum := by
  induction h with
  | basic h => exact ⟨_, h, by simp⟩
  | call h =>
    obtain ⟨m, exec, hm⟩ := service _ _ _ h
    exact ⟨m, exec, by simpa⟩
  | seq _ _ ih jh =>
    obtain ⟨_, ha, h₁⟩ := ih
    obtain ⟨_, hb, h₂⟩ := jh
    exact ⟨_, ha.seq hb, by rw [List.map_append, List.sum_append]; omega⟩
  | @branch test a b s t n l _ ih =>
    obtain ⟨m, ha, h₁⟩ := ih
    refine ⟨1 + m, Executes.branch ?_, by omega⟩
    split at ha <;> rename_i h <;> simpa only [h, Bool.false_eq_true, ↓reduceIte] using ha
  | stop h => exact ⟨_, Executes.loop_stop h, by simp⟩
  | step h _ _ ih jh =>
    obtain ⟨_, ha, h₁⟩ := ih
    obtain ⟨_, hb, h₂⟩ := jh
    exact ⟨_, Executes.loop_step h ha hb, by rw [List.map_append, List.sum_append]; omega⟩

theorem Eval.runsIn {input output : Bits} {limit : Nat}
    (h : Eval port b (State.initial input) t n l) (result : t.reg 1 = output)
    (service : Implements p port fee)
    (bound : input.length + n + output.length + (l.map fee).sum ≤ limit) :
    RunsIn (b.link p) input output limit := by
  obtain ⟨m, exec, hm⟩ := h.realize service
  exact ⟨_, _, exec.halts, result, by omega⟩

end Block
end GI.RAM
