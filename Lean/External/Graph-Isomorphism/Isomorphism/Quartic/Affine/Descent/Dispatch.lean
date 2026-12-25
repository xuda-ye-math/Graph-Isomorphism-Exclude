module

public import Isomorphism.Quartic.Affine.Descent.Effective
public import GIMachine.Quartic.Affine.Descent.Words

@[expose] public section

/-!
# Selecting and dispatching affine instructions

A temporary frame holds the input while the selector runs. The simple
branch recovers it, and the proper-cut branch sends it to the quotient
packet constructor. A failure bit on an upper return skips the residual.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula Labels GI.Vector.Affine GI.RAM.First.Quartic.LabelStack
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem stage (h : Selects D) :
    Routine (fun z : Positive i => z.d) (fun z => z.cap) (fun z => z.input) (Positive.staged D) := by
  intro α f k
  let x := fun a => (f a).input
  have sub := (h f (k+1)).framed x
  refine ((Flow.word ?_).seq sub).seq (Flow.word ?_)
  · have hw := Restrict.input x
    exact (Listed.Pack.frame_word hw).append hw
  · apply flag_word
    exact (Restrict.input _).congr (fun a => frame_eq _ _)

theorem effective_leaf (h : Simple D) : Effective (solveLeaf D) := by
  apply effective_rule
  intro α f k
  refine ((Flow.word ?_).seq (h f k)).seq (Flow.word ?_)
  · exact (readPair (Restrict.input (fun a => pair (f a).input []))).1
  · exact done_word (Restrict.input _)

theorem effective_fail : Effective failed := by
  intro α d c x j good k
  have hj : j = fun _ => Jump.done [false] := funext good
  rw [hj]
  exact Flow.word (Word.const _ (Jump.done [false]).word)

theorem effective_return (E : Evaluates) : Effective (returned i) := by
  apply effective_arrange Return.expose
  apply effective_either
  · apply effective_rule
    apply Routine.formula
    exact @Restore.transform i
  · unfold resumed
    apply effective_arrange
    · intro α Γ f h
      exact flag_word h
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Residual.transform i E
    exact @effective_fail

theorem effective (E : Evaluates) (h : Selects D) (g : Simple D) : Effective (program D) := by
  apply effective_either
  · exact @effective_return i E
  · apply effective_prepare (stage D h)
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Upper.transform i
    exact @effective_leaf i D g

end GI.RAM.First.Quartic.Inflation.Affine.Descent
