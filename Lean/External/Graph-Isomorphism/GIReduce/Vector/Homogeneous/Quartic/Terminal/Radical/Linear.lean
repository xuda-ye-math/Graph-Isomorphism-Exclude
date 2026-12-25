module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Run
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Operator

@[expose] public section

/-!
# The linear kernel on an arbitrary permutation cover

Compute a normal subgroup with solvable image containing the full
kernel. The identity-stabilizer computation on that subgroup can then
be returned to the original permutation domain without losing any
generators of the kernel. The cover itself has no factor restriction.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical.Linear

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d)

def radical := compute N.domain N.action.left.rangeRestrict
  N.action.left.rangeRestrict_surjective N.bounded (N.domain.reduce N.gens)
  ((N.domain.reduce_eq _).trans N.generated) (Operator.test N) (Operator.test_iff N)

def rows := (radical N).node.gens

theorem short : (rows N).length ≤ Fintype.card P ^ 2 := (radical N).node.short

theorem hidden : N.action.left.ker ≤ listGroup (rows N) := by
  rw [rows,(radical N).node.generated]
  exact N.action.left.ker_rangeRestrict.ge.trans (radical N).hidden

theorem soluble : Group.IsSolvable (N.restrict (rows N)).action.left.range := by
  let U := listGroup (rows N)
  let π := N.action.left.rangeRestrict
  have : Group.IsSolvable (U.map π) := by
    change Group.IsSolvable ((listGroup (radical N).node.gens).map π)
    rw [(radical N).node.generated]
    exact (radical N).soluble
  let f := π.subgroupMap U
  apply solvable_range_via f (MonoidHom.id _) _ (by infer_instance)
  intro g hg
  exact congrArg Subtype.val (congrArg Subtype.val hg)

def kernel := N.domain.reduce
  ((Operator.kernel (N.restrict (rows N)) (soluble N)).map (listGroup (rows N)).subtype)

theorem bound : (kernel N).length ≤ Fintype.card P ^ 2 := N.domain.reduce_bound _

theorem exact_kernel : listGroup (kernel N) = N.action.left.ker := by
  let H := listGroup (rows N)
  let l : List H := Operator.kernel (N.restrict (rows N)) (soluble N)
  have hl : listGroup l = N.action.left.ker.subgroupOf H :=
    Operator.kernel_eq (N.restrict (rows N)) (soluble N)
  rw [kernel,N.domain.reduce_eq]
  change listGroup (l.map H.subtype) = _
  rw [listGroup_map,hl]
  exact Subgroup.map_subgroupOf_eq_of_le (hidden N)


end GI.Vector.Homogeneous.Terminal.Radical.Linear
