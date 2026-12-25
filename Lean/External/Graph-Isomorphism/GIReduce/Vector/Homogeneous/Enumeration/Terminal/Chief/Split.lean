module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Plan

@[expose] public section

/-!
# Choosing a section for a projected row

Any ambient operator that preserves the quotient map and kills its
kernel determines a section. The ordered quotient basis depends only
on the quotient map and the original columns, so the computed tests
can use this section without changing the installed cell.
-/

noncomputable section

namespace GI.FiniteAlgebra.SplitColumns

open Module

variable {K U W R : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (z : SplitColumns K U W R)

structure Split where
  projector : End K U
  same : ∀ v, z.q (projector v) = z.q v
  zero : ∀ v, z.q v = 0 → projector v = 0

namespace Split

variable {z} (s : z.Split)

def columns : SplitColumns K U W R :=
  { z with
    inc := s.projector.comp z.inc
    same := fun w => (s.same (z.inc w)).trans (z.same w) }

theorem block : s.columns.block = s.projector := by
  apply LinearMap.ext
  intro v
  change s.projector (z.inc (z.q v)) = s.projector v
  have h := s.zero (z.inc (z.q v) - v)
    (by rw [map_sub,z.same,sub_self])
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem basis : s.columns.quotientBasis = z.quotientBasis := rfl

end Split

end GI.FiniteAlgebra.SplitColumns

end
