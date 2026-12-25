module

public import Isomorphism.Quartic.Affine.Descent.Dispatch
public import GIMachine.Enumeration.Affine.Descent.Machine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Descent.Routine

@[expose] public section

/-!
# Selecting and dispatching affine instructions
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open Formula Labels GI.Vector.Affine GI.RAM.First.Quartic.LabelStack
open GI.RAM.QuarticProjection.Inflation.Linear

variable {i : ℕ} (D : ∀ d, Procedures d i)

theorem enumerationStage (h : EnumerationSelects D) :
    Routine (fun z : Positive i => z.d) (fun z => z.enumerationCap) (fun z => z.input) (Positive.staged D) := by
  intro α f k
  let x := fun a => (f a).input
  have sub := (h f (k+1)).framed x
  refine ((Flow.word ?_).seq sub).seq (Flow.word ?_)
  · have hw := Restrict.input x
    exact (Listed.Pack.frame_word hw).append hw
  · apply flag_word
    exact (Restrict.input _).congr (fun a => frame_eq _ _)

theorem effective_leaf_enumeration (h : EnumerationSimple D) : Effective (enumerationSolveLeaf D) := by
  apply effective_rule
  intro α f k
  refine ((Flow.word ?_).seq (h f k)).seq (Flow.word ?_)
  · exact (readPair (Restrict.input (fun a => pair (f a).input []))).1
  · exact done_word (Restrict.input _)

theorem effective_return_enumeration (E : Evaluates) : Effective (enumerationReturned i) := by
  apply effective_arrange Return.expose
  apply effective_either
  · apply effective_rule
    apply Routine.formula
    exact @Restore.transform i
  · unfold enumerationResumed
    apply effective_arrange
    · intro α Γ f h
      exact flag_word h
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Residual.transform i E
    exact @effective_fail

theorem enumerationEffective (E : Evaluates) (h : EnumerationSelects D) (g : EnumerationSimple D) : Effective (enumerationProgram D) := by
  apply effective_either
  · exact @effective_return_enumeration i E
  · apply effective_prepare (enumerationStage D h)
    apply effective_either
    · apply effective_rule
      apply Routine.formula
      exact @Upper.transform i
    exact @effective_leaf_enumeration i D g

end GI.RAM.First.Quartic.Inflation.Affine.Descent
