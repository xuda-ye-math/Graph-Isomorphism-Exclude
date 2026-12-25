module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Basic

@[expose] public section

/-!
# An elementary abelian interval above a normal subgroup

The prime and all generators belong to the witness. Only the upper
subgroup changes when passing to a nonzero invariant subspace.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.ChiefStep

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]

structure Elementary (N : Frame.{0,0} p P d) (B : N.NormalNode) where
  upper : N.NormalNode
  strict : B.group < upper.group
  q : ℕ
  prime : q.Prime
  small : q ≤ Fintype.card P
  comm : IsMulCommutative (sectionGroup B.group upper.group)
  powers : ∀ x : sectionGroup B.group upper.group, x ^ q = 1

end GI.Vector.Affine.Frame.Chief
