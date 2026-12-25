module

public import GIMachine.Stacks.Layout

@[expose] public section

/-!
# A complete TM2 instruction as straight bit code

The source state determines the finite branch at compile time. Only
a read of an actual stack needs bit tests. Calls and returns in the
source compiler have already become ordinary stack instructions.
-/

noncomputable section

namespace GI.RAM.Stacks

open Turing

variable {K Λ σ : Type} {Γ : K → Type}

namespace Layout

variable (A : Layout Γ Λ σ) (s : State)

variable [DecidableEq K]

def instruction : TM2.Stmt Γ Λ σ → σ → Program
  | .push k f q, v => .seq (prepend (A.addr k) ((A.alphabet k).letter (f v))) (instruction q v)
  | .peek k f q, v => (A.alphabet k).inspect (A.addr k) fun x => instruction q (f v x)
  | .pop k f q, v => (A.alphabet k).take (A.addr k) fun x => instruction q (f v x)
  | .load f q, v => instruction q (f v)
  | .branch f q r, v => cond (f v) (instruction q v) (instruction r v)
  | .goto f, v => prepend A.pc (A.ctrl.letter (f v,v))
  | .halt, _ => .skip

variable (free : s.reg A.pc = [])

include free in
theorem instruction_run (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Straight (A.instruction q v) (A.bare s S) (A.state s (TM2.stepAux q v S)) := by
  induction q generalizing v S with
  | push k f q ih =>
    rw [instruction,TM2.stepAux]
    refine (prepend_run _ _ _).seq ?_
    rw [A.stack,← Book.pack_cons,A.update]
    exact ih _ _
  | peek k f q ih =>
    rw [instruction,TM2.stepAux]
    exact (A.alphabet k).inspect_run (A.stack s S k) (ih _ _)
  | pop k f q ih =>
    rw [instruction,TM2.stepAux]
    apply (A.alphabet k).take_run (A.stack s S k)
    rw [A.update]
    exact ih _ _
  | load f q ih =>
    rw [instruction,TM2.stepAux]
    exact ih _ _
  | branch f q r ih jh =>
    rw [instruction,TM2.stepAux]
    cases f v
    · exact jh _ _
    · exact ih _ _
  | goto f =>
    have h := prepend_run A.pc (A.ctrl.letter (f v,v)) (A.bare s S)
    rw [A.outside s S A.apart,free,List.append_nil] at h
    exact h
  | halt =>
    rw [instruction,TM2.stepAux,A.halt s free]
    exact .skip _

def tick (m : Λ → TM2.Stmt Γ Λ σ) : Program :=
  A.ctrl.read A.pc fun z => A.instruction (m z.1) z.2

include free in
theorem tick_run (m : Λ → TM2.Stmt Γ Λ σ) (l : Λ) (v : σ) (S : ∀ k, List (Γ k)) :
    Straight (A.tick m) (A.state s ⟨some l,v,S⟩)
      (A.state s (TM2.stepAux (m l) v S)) := by
  apply A.ctrl.read_run (x := (l,v)) (w := [])
  · rw [A.at_pc,List.append_nil]
    rfl
  · rw [state,State.set_set,State.set_eq _ ((A.outside s S A.apart).trans free)]
    exact A.instruction_run s free (m l) v S

end Layout

end GI.RAM.Stacks
