module

public import Isomorphism.SingleExponential.Projection.Affine.Solver
public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Uniform programs for affine descent
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine Formula
open GI.RAM.QuarticProjection GI.RAM.QuarticProjection.Inflation.Linear

universe v w

variable {i : ℕ} (D : ∀ d, Procedures d i)

def SingleExponentialSelects := Routine (fun z : Positive i => z.d) (fun z => z.singleExponentialCap)
  (fun z => z.input) (Positive.selection D)

def SingleExponentialSimple := Routine (fun z : Leaf i => z.d) (fun z => z.singleExponentialCap)
  (fun z => z.input) (Leaf.result D)

abbrev SingleExponentialSolver (k i : ℕ) (D : ∀ d, Procedures d i) :=
  GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine.Solver k i (fun d => (D d).solver)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
