module

public import Isomorphism.Quartic.Affine.Principal.Attach
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Principal.Build
public import Isomorphism.SingleExponential.Affine.Principal.Ending
public import Isomorphism.SingleExponential.Affine.Descent.Policy

@[expose] public section

/-!
# Attaching the principal chain to its terminal call
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

namespace Chain

theorem singleExponentialAttach (h : SingleExponentialBuilds H i) :
    Routine (fun z : LinearCase i => z.d) (fun z => z.singleExponentialCap) LinearCase.packet
      (fun z => (final H z).input) := by
  intro α f k
  let x := fun j => (f j).packet
  let z := fun j => (f j).toLeaf
  have run := (h z (k+1)).framed x
  refine ((Flow.word ?_).seq run).seq (Flow.word ?_)
  · have hw := Restrict.input x
    have h₁ := hw
    unfold x LinearCase.packet at h₁
    obtain ⟨_,h₂⟩ := Fields.split h₁
    exact (Fields.frame_word hw).append (Fields.split h₂).2
  · have hw := Restrict.input (fun j => Driver.frame (x j) ++ output H (z j))
    obtain ⟨hx,hy⟩ := Fields.split hw
    exact (Fields.frame_word hy).append hx

end Chain

theorem Ending.singleExponentialAttach (T : Ending a i) (h : Chain.SingleExponentialBuilds H i) (r : T.SingleExponentialRuns) :
    SingleExponentialLinearRoutine (T.solver H) := by
  intro α f k
  exact (Chain.singleExponentialAttach H h f k).seq (r (fun j => Chain.final H (f j)) k)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
