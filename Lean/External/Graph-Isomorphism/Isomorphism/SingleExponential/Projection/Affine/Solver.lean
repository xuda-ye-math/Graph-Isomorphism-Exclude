module

public import Isomorphism.SingleExponential.Projection.Affine.Site

@[expose] public section

/-!
# Uniform bounded affine service

A single bit program reads the degree and the exact numbered input.
The charge depends only on the original bound and the degree. It
does not depend on the semantic cost field of the affine algorithm.
-/

noncomputable section
namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Faithful
open GI.SingleExponential.Inflation (capacity)
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)

variable {i : ℕ} (A : ∀ d, Inflated.AffineSolver d i)

def response (z : Problem i) (hf : Inflated.AffineInput z.M i z.N) :=
  reply z.u ((A z.d).run z.N z.x hf).1.answer

structure Solver (k i : ℕ) (A : ∀ d, Inflated.AffineSolver d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ (z : Problem i) (hf : Inflated.AffineInput z.M i z.N) (s : State),
    s.reg 26 = Codec.nat.put z.d → Clean k s →
    RunsTo code (s.set 0 z.input) (s.set 0 (response A z hf)) (C * (capacity z.d i z.N) ^ b)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
