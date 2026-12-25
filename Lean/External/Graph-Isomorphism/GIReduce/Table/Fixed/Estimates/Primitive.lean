module

public import GIReduce.Table.Fixed.Estimates.Product
public import GITheory.Group.Linear.Product

@[expose] public section

/-!
# The affine series bound from primitive linear groups
-/

namespace GI.Tables.Fixed

theorem affine_sizes_of_primitive (bound : Linear.PrimitiveBound.{0} 3) {d k}
    (x : ImageTask d k) (D : Chain x.P x.b ⊥)
    (M : Subgroup x.P) [M.Normal] (hne : M ≠ ⊥) (hab : IsMulCommutative M) :
    D.sizes.prod ≤ x.N^4 :=
  affine_sizes_of_linear bound.irreducible x D M hne hab

end GI.Tables.Fixed
