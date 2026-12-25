module

public import Isomorphism.Quartic.Affine.Induced.Conditional
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Digit.Interface

@[expose] public section

/-!
# Branching on the first answer
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula GI.Vector.Affine GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear

variable {A : Frame.Images} {E : Short.Engine} {a i : ℕ}

theorem singleExponentialComplete (A : Frame.Images) (E : Short.Engine) (digits : Digit.SingleExponentialRuns i E) :
    Descent.Routine (fun z : Principal.Final a i => z.d) (fun z => z.singleExponentialCap)
      (pending A E) (ending A E a i).output := by
  intro α z k
  let ok := fun t => (first A E (z t)).isSome
  have hw := presence (A := A) (E := E) z (Restrict.input (pending A E ∘ z))
  refine Flow.seq (Flow.word hw) (Flow.branch ok ?_ ?_)
  · let β := {t // ok t = true}
    let s : β → Success A E a i := fun t =>
      ⟨z t.val,(first A E (z t.val)).get t.property,(Option.some_get _).symm⟩
    let call := (digits (fun t => (s t).digit) (k+1)).framed (fun t => (s t).keep)
    exact Flow.seq (Flow.word (Success.restart s (Restrict.input _)))
      (call.seq (Flow.word (Success.restore s (Restrict.input _))))
  unfold Flow.Only
  apply Flow.word
  apply (Word.bit _ false).congr
  intro t
  have hz : first A E (z t.val) = none := by
    have h : (first A E (z t.val)).isSome = false := t.property
    cases he : first A E (z t.val) with
    | none => rfl
    | some b => rw [he] at h; contradiction
  exact (empty (z t.val) hz).symm

end GI.RAM.First.Quartic.Inflation.Affine.Induced
