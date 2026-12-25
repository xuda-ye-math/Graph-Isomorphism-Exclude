module

public import GITheory.Table.Layer
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# A faithful auxiliary representation of a primitive image

The number of clusters can grow logarithmically in the original row
degree. The local permutation image can grow polynomially in the
parameter factor and the row degree. No coset labels, answers, or
oracle decisions occur in this group-theoretic interface.
-/

namespace GI.Tables.Label


structure Representation (H : Type) [Group H] where
  n : ℕ
  m : ℕ
  positive : 1 ≤ n
  action : RightAction H (Fin n)
  faithful : Function.Injective action.toPerm
  outer : RightAction H (Fin m)
  layer : Layer action outer

namespace Representation

variable {H : Type} [Group H] (z : Representation H)

structure Bounded (b d c : ℕ) : Prop where
  degree : z.n ≤ b
  clusters : z.m ≤ Nat.clog 2 b
  order : ∀ j, Nat.card (z.layer.children j).action.toPerm.range ≤ (Scales.mk d).P ^ c * b ^ c

end Representation

end GI.Tables.Label
