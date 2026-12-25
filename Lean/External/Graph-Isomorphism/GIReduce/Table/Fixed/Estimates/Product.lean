module

public import GIReduce.Table.Fixed.Estimates.Affine
public import GIReduce.Table.Fixed.Dual
public import GITheory.Group.Affine.Reduction

@[expose] public section

/-!
# The abelian product of a lifted affine series

Both the series orientation and the choice of its generators disappear
from the numerical statement. Only the irreducible prime-field linear
image remains to be estimated.
-/

namespace GI.Tables.Fixed

theorem affine_sizes_of_linear (bound : Linear.AbelianBound.{0} 3) {d k}
    (x : ImageTask d k) (D : Chain x.P x.b ⊥)
    (M : Subgroup x.P) [M.Normal] (hne : M ≠ ⊥) (hab : IsMulCommutative M) :
    D.sizes.prod ≤ x.N^4 := by
  have hf : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  rw [← D.ascending_prod,D.ascending.abelianOrder_eq]
  have hu := x.primitive.affine_product hf hne bound
  rw [Nat.card_fin] at hu
  exact hu.trans (Nat.pow_le_pow_left x.rows _)

end GI.Tables.Fixed
