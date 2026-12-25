module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Node
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Local

@[expose] public section

/-!
# Faithfulness and genuine linearity of the root action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Primitive
open scoped GI.Position.Batches.Evaluation

namespace Cell

variable (x : Cell)

theorem genuine : Mail.Genuine x.job := by
  intro g h v
  exact (Evaluation.linear (U := x.V) (Evaluation.conjugation (ZMod x.p) x.D.model)).act_mul
    g h v

theorem faithful : Span.Faithful x.job := by
  intro a b e
  apply MulOpposite.unop_injective
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro v
  have h := DFunLike.congr_fun e (Evaluation.endEval (ZMod x.p) (E := x.F) v)
  exact congrArg (fun f : End x.F x.V →ₗ[ZMod x.p] x.V => f 1) h

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

