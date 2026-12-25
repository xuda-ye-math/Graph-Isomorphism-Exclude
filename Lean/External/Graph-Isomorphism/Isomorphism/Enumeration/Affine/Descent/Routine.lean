module

public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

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

def EnumerationSelects := Routine (fun z : Positive i => z.d) (fun z => z.enumerationCap)
  (fun z => z.input) (Positive.selection D)

def EnumerationSimple := Routine (fun z : Leaf i => z.d) (fun z => z.enumerationCap)
  (fun z => z.input) (Leaf.result D)

structure EnumerationSolver (k i : ℕ) (D : ∀ d, Procedures d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ (z : Problem i) (hf : Inflated.AffineInput z.M i z.N) (s : State),
    s.reg 26 = Codec.nat.put z.d → Clean k s →
    RunsTo code (s.set 0 z.input) (s.set 0 (z.output D hf)) (C * z.enumerationCap ^ b)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
