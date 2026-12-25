module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Height.Equations.Open

@[expose] public section

/-!
# Potential of a type in an executed elementary equation

For every supporting slot the type image is a section of the slot
modulo its full terminal witness. The unit drop remains valid after
a two-copy presentation has been referenced back to the original
parent. The supporting order bound applies to the specified slot.
-/

namespace GI.Faithful.Ordinary.Frame.Equation

open GI.Faithful.Ordinary.Elementary GI.Abelian.Types GI.Height
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}

attribute [local instance] Task.finiteImage

variable (x : F.Equation hd k) (hx : x.Inside)
    (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (a : x.source.request.task.Label F)

include hx models outer

theorem price_at (i : Fin F.m) (hi : i ∈ x.source.request.task.supporters F x.live a)
    (hn : Nontrivial (image a)) :
    potential (image a) + 1 ≤ potential (F.Part i) := by
  have h := x.source.supports x.live a i hx hi
  have hp := h.drop models outer
  have ht : 0 < height (F.Part i) := by
    have := height.positive (image a)
    omega
  have hm : GI.Height.mass (F.Upper i) ≤ GI.Height.mass (F.Part i) :=
    GI.Height.mass.image (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  exact le_sub_iff_add_le.mp (potential.unit hn (hp.trans_lt (Nat.sub_lt ht Nat.one_pos))
    ((GI.Height.mass.of_section h.section_image).trans hm))

theorem price (hn : Nontrivial (image a)) :
    potential (image a) + 1 ≤ F.taskPotential := by
  obtain ⟨i,hi⟩ := x.supports hx a
  exact (x.price_at hx models outer a i hi.chosen hn).trans (F.part_potential i)

omit hx in
theorem copy_price (z : GeneratorCoset F.Fiber) (y : (F.originalFrame z).Equation hd k)
    (hy : y.Inside) (b : y.source.request.task.Label (F.originalFrame z))
    (hn : Nontrivial (image b)) :
    potential (image b) + 1 ≤ F.taskPotential :=
  (y.price hy models outer b hn).trans (F.original_potential z)

end GI.Faithful.Ordinary.Frame.Equation
