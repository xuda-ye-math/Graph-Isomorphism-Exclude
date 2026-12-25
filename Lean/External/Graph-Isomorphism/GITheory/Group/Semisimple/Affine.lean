module

public import GITheory.Group.Semisimple.Linear
public import GITheory.Group.Linear.Primitive

@[expose] public section

/-!
# The affine primitive bound from a simple-group estimate

A primitive irreducible image contributes the class-two cost and
the cost of a radical-free quotient of its centralizer. Combining the
two reductions, then restoring the translation group, adds fourteen
to twice the exponent in the simple-group estimate.
-/

namespace GI.Simple.SectionBound

open Linear
open scoped Linear

universe u

variable {c : ℕ} (bound : SectionBound.{u} c)
include bound

theorem residual : ResidualBound.{u} (2*c) := by
  intro p _ V _ _ _ H _ A E _ _ h hr _
  let C := Subgroup.centralizer (E : Set H)
  let N := A.subgroupOf C
  have hz : (QuotientGroup.mk' N).ker ≤ Subgroup.center C := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp x.property _ (h.le ha)).symm
  exact hr.linear_section bound (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hz
    (H.subtype.comp C.subtype) (H.subtype_injective.comp C.subtype_injective)

theorem irreducible : AbelianBound.{u} (13+2*c) := bound.residual.primitive.irreducible

theorem affine {G : Type u} {X : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hne : M ≠ ⊥) :
    abelianOrder G ≤ (Nat.card X)^(14+2*c) := by
  rw [show 14+2*c=13+2*c+1 by omega]
  exact h.affine_product hf hne bound.irreducible

end GI.Simple.SectionBound

namespace GI.Simple.OuterBound

universe u

variable {c : ℕ} (bound : OuterBound.{u} c)
include bound

theorem residual : Linear.ResidualBound.{u} (2*c) := bound.sectionBound.residual

theorem irreducible : Linear.AbelianBound.{u} (13+2*c) := bound.sectionBound.irreducible

theorem affine {G : Type u} {X : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hne : M ≠ ⊥) :
    abelianOrder G ≤ (Nat.card X)^(14+2*c) :=
  bound.sectionBound.affine h hf hne

end GI.Simple.OuterBound
