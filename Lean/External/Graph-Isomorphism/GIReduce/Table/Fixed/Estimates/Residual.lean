module

public import GIReduce.Table.Fixed.Estimates.Primitive
public import GITheory.Group.Linear.Solvable

@[expose] public section

/-!
# Unconditional solvable case and the radical-free residual

The constants in these elementary bounds are independent of the input,
the chosen series and the simplicity types.
-/

namespace GI.Tables.Fixed

variable {d k : ℕ} (x : ImageTask d k) (D : Chain x.P x.b ⊥)

theorem solvable_sizes [Group.IsSolvable x.P] : D.sizes.prod ≤ x.N^14 := by
  have : Nonempty (Fin x.b) := Fin.pos_iff_nonempty.mp (lt_of_le_of_lt (Nat.zero_le d) x.large)
  have hf : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  rw [← D.ascending_prod,D.ascending.abelianOrder_eq,abelianOrder.of_solvable]
  have hu := x.primitive.solvable_polynomial hf
  rw [Nat.card_fin] at hu
  exact hu.trans (Nat.pow_le_pow_left x.rows _)

theorem affine_sizes_of_residual {c : ℕ} (bound : Linear.ResidualBound.{0} c)
    (M : Subgroup x.P) [M.Normal] (hne : M ≠ ⊥) (hab : IsMulCommutative M) :
    D.sizes.prod ≤ x.N^(14+c) := by
  have hf : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective
  rw [← D.ascending_prod,D.ascending.abelianOrder_eq]
  have hu := x.primitive.affine_product hf hne bound.primitive.irreducible
  rw [Nat.card_fin,show 13+c+1=14+c by omega] at hu
  exact hu.trans (Nat.pow_le_pow_left x.rows _)

end GI.Tables.Fixed
