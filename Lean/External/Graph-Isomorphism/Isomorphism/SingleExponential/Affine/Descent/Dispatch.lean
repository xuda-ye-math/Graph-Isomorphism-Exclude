module

public import Isomorphism.Quartic.Affine.Descent.Dispatch
public import GIMachine.SingleExponential.Affine.Descent.Machine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Descent.Routine

@[expose] public section

/-!
# Selecting and dispatching affine instructions
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula Labels GI.Vector.Affine GI.RAM.First.Quartic.LabelStack
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem singleExponentialStage (h : SingleExponentialSelects D) :
    Routine (fun z : Positive i => z.d) (fun z => z.singleExponentialCap) (fun z => z.input) (Positive.staged D) := by
  intro α f k
  let x := fun a => (f a).input
  have sub := (h f (k+1)).framed x
  refine ((Flow.word ?_).seq sub).seq (Flow.word ?_)
  · have hw := Restrict.input x
    exact (Listed.Pack.frame_word hw).append hw
  · apply flag_word
    exact (Restrict.input _).congr (fun a => frame_eq _ _)

theorem effective_leaf_singleExponential (h : SingleExponentialSimple D) : Effective (singleExponentialSolveLeaf D) := by
  apply effective_rule
  intro α f k
  refine ((Flow.word ?_).seq (h f k)).seq (Flow.word ?_)
  · exact (readPair (Restrict.input (fun a => pair (f a).input []))).1
  · exact done_word (Restrict.input _)

theorem effective_return_singleExponential (E : Evaluates) : Effective (singleExponentialReturned i) := by
  apply effective_arrange Return.expose
  apply effective_either
  · apply effective_rule
    apply Routine.formula
    exact @Restore.transform i
  · unfold singleExponentialResumed
    apply effective_arrange
    · intro α Γ f h
      exact flag_word h
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Residual.transform i E
    exact @effective_fail

theorem singleExponentialEffective (E : Evaluates) (h : SingleExponentialSelects D) (g : SingleExponentialSimple D) : Effective (singleExponentialProgram D) := by
  apply effective_either
  · exact @effective_return_singleExponential i E
  · apply effective_prepare (singleExponentialStage D h)
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Upper.transform i
    exact @effective_leaf_singleExponential i D g

end GI.RAM.First.Quartic.Inflation.Affine.Descent
