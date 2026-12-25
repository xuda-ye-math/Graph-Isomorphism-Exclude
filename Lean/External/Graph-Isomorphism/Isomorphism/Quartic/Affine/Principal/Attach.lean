module

public import Isomorphism.Quartic.Affine.Principal.Build
public import Isomorphism.Quartic.Affine.Principal.Solver
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Policy

@[expose] public section

/-!
# Attaching the principal chain to its terminal call

The chain is computed from a copy of the original input. Both target
vectors and the original packet are preserved byte for byte while the
restriction and packing are constructed.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear


variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

namespace Chain

def final (z : LinearCase i) : Final a i :=
  ⟨z,built H z.toLeaf⟩

theorem attach (h : Builds H i) :
    Routine (fun z : LinearCase i => z.d) (fun z => z.cap) LinearCase.packet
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

theorem Ending.attach (T : Ending a i) (h : Chain.Builds H i) (r : T.Runs) :
    LinearRoutine (T.solver H) := by
  intro α f k
  exact (Chain.attach H h f k).seq (r (fun j => Chain.final H (f j)) k)

theorem attach_standard (E : Short.Engine) (h : Chain.Builds H i) (r : Finishes a i E) :
    PrincipalRoutine i E H := by
  intro α f k
  exact (Chain.attach H h f k).seq (r (fun j => Chain.final H (f j)) k)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
