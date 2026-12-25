module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Elementary.Component
public import GIReduce.Bound.Ordinary.Elementary.Interval
public import GIReduce.Bound.Height.Align.Central
public import GIReduce.Bound.Height.Upper
public import GITheory.Group.Height.Section.Closure

@[expose] public section

/-!
# The full terminal witness acts trivially on a residual piece

Work anywhere inside the remaining abelian interval. Each supporting
factor acts through its upper quotient by the entire terminal witness.
This gives the prescribed height drop on the full component image,
even when the normal series interleaves slots.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.Height
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} (F : Ordinary.Frame j)

namespace Slots

variable (B U : Slice j.base) [v : B.VectorLayer U] (hb : j.cover.denominator ≤ B.group)

theorem central (hl : (F.partSlice (some false)).group ≤ B.group)
    (hu : U.group ≤ F.leftover.group)
    (i : Fin F.m) (g : F.kernel) (hg : (F.lift i g).val ∈ F.witnessSlice.group)
    (x : Space B U) (hx : x ∈ piece F B U hb i) :
    (action B U).act g.val x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [coordinate_act F B U hb i g x hx]
  obtain ⟨a,ha,he⟩ : ∃ a : j.cover.group, a ∈ U.group ∧ B.cover.project a = x.toMul.val :=
    x.toMul.property
  have h : B.cover.project ((F.lift i g).val⁻¹ * a * (F.lift i g).val * a⁻¹) = 1 :=
    B.cover.ker_project.ge (hl (F.leftover_central _ hg a (hu ha)))
  have hy : B.cover.project (F.lift i g).val = (coordinate F B hb i g).val :=
    congrArg (Ordinary.Frame.lower B hb) (F.value i g)
  have hz : B.cover.project a = x.toMul.val := he
  erw [map_mul,map_mul,map_mul,map_inv,map_inv,hy,hz,mul_inv_eq_one] at h
  exact h

end Slots

namespace Task

variable {k : ℕ} {hd : 5 ≤ d} {B U : Slice (j.single hd).J}
    [v : B.VectorLayer U] (q : Task B U k)

noncomputable def upperCoord (i : Fin F.m) : q.Γ F →* F.Upper i :=
  ((QuotientGroup.mk' (GI.Height.terminal (F.Part i))).comp (F.localMap i)).comp
    (q.asKernel F)

variable (hl : (F.partSlice (some false)).group ≤ B.group) (hu : U.group ≤ F.leftover.group)
    (a : q.Label F) (i : Fin F.m) (hi : Occurs q.leaf.source.ambient (q.Piece F i) a)

include hl hu hi

theorem witness_section : IsSection (F.Upper i) (image a) := by
  apply hi.image_section (semisimple_normal q.leaf.simple (q.Γ F)) (q.upperCoord F i)
  intro g hg x hx
  exact Slots.central (v := v) F B U q.entry.above hl hu i (q.asKernel F g) (F.lift_witness i _ hg) x hx

local instance finiteImage (a : q.Label F) : Finite (image a) :=
  Finite.of_surjective _ (component a).left.rangeRestrict_surjective

theorem witness_drop (models : GI.CFSG.Factors)
    (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) :
    height (image a) ≤ height (F.Part i) - 1 := by
  exact (height.section_of_estimates models estimates (q.witness_section F hl hu a i hi)).trans
    (F.upper_height i)

end Task
end GI.Faithful.Ordinary.Elementary
