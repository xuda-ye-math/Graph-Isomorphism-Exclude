module

public import GIReduce.Table.Fixed.Estimates.Residual
public import GITheory.Group.Semisimple.Primitive

@[expose] public section

/-!
# The affine series bound with one simple-group premise

No hypothesis is made about the solvability of outer automorphism groups.
-/

namespace GI.Tables.Fixed

theorem affine_sizes_of_outer {c : ℕ} (bound : Simple.OuterBound.{0} c) {d k}
    (x : ImageTask d k) (D : Chain x.P x.b ⊥)
    (M : Subgroup x.P) [M.Normal] (hne : M ≠ ⊥) (hab : IsMulCommutative M) :
    D.sizes.prod ≤ x.N^(14+2*c) :=
  affine_sizes_of_residual x D bound.residual M hne hab

end GI.Tables.Fixed

namespace GI.Tables.Fixed

theorem sizes_of_outer_degree {c : ℕ} (bound : Simple.OuterDegree.{0} c) {d k}
    (x : ImageTask d k) (D : Chain x.P x.b ⊥) : D.sizes.prod ≤ x.N^(14+2*c) := by
  have hf : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  rw [← D.ascending_prod,D.ascending.abelianOrder_eq]
  have hu := x.primitive.abelian_product hf bound
  rw [Nat.card_fin] at hu
  exact hu.trans (Nat.pow_le_pow_left x.rows _)

end GI.Tables.Fixed
