module

public import GIMachine.Auxiliary.SingleExponential.Components.Comparison

@[expose] public section

/-!
# Projection maps of a rectangle

Project the whole ambient algebra for the two ideals, and just the
charged subspace for their common rectangle. Each map is the identity
on the indicated range.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W] (q : Comparison p G X W)
    (z : q.Address)

abbrev rightMap : W →ₗ[ZMod p] W := LinearMap.mulRight (ZMod p) z.2.val.val
abbrev leftMap : W →ₗ[ZMod p] W := LinearMap.mulLeft (ZMod p) z.1.val.val
abbrev pieceMap : q.V →ₗ[ZMod p] W :=
  (q.rightMap z).comp ((q.leftMap z).comp q.V.subtype)

theorem right_range : LinearMap.range (q.rightMap z) = q.rightSpace z := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change y * z.2.val.val * z.2.val.val = y * z.2.val.val
    rw [mul_assoc,show z.2.val.val * z.2.val.val = z.2.val.val from
      congrArg Subtype.val z.2.property.1.eq]
  exact fun hx => ⟨x,hx⟩

theorem left_range : LinearMap.range (q.leftMap z) = q.leftSpace z := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    change z.1.val.val * (z.1.val.val * y) = z.1.val.val * y
    rw [← mul_assoc,show z.1.val.val * z.1.val.val = z.1.val.val from
      congrArg Subtype.val z.1.property.1.eq]
  exact fun hx => ⟨x,hx⟩

theorem piece_range : LinearMap.range (q.pieceMap z) = q.space z := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact q.invariant.cut_mem z y.property
  exact fun hx => ⟨⟨x,hx.1⟩,cut_eq _ _ _ hx⟩

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
