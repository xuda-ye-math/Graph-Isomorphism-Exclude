module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative
public import GIReduce.Algebra.Finite.Selection.Run
public import GIReduce.Algebra.Finite.Affine.Transport
public import GIReduce.Algebra.Finite.Scalar.Operators
public import GITheory.Abelian.Types.RegularCopies

@[expose] public section

/-!
# Recovering the terminal denominator by a solvable probe

Given generators of the full preimage of the cyclic subgroup, let
that subgroup act by left multiplication on its operator algebra.
Only the cyclic image acts on this module. The stabilizer of the
identity extracts the entire invisible denominator.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Abelian.Types

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w t} {C : Split.Cyclic A.top.ker d u}

structure LiftList (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u) where
  gens : List N.G
  generated : listGroup gens = A.preimage C
  short : gens.length ≤ Fintype.card P ^ 2

namespace LiftList

variable (S : LiftList A C)

def read (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u) :
    A.preimage C →* A.cyclicGroup C :=
  A.denote.subgroupComap (A.cyclicGroup C)

def representation (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u) :=
  N.action.comap (A.preimage C).subtype

theorem read_iff (g : A.preimage C) :
    read A C g = 1 ↔ (representation A C).left g = 1 := by
  have h : g.val ∈ A.output.ker := A.kernel ▸ A.preimage_inside C g.property
  change (show A.cyclicGroup C from read A C g) = 1 ↔ _
  rw [Subtype.ext_iff]
  change g.val ∈ A.denote.ker ↔ _
  rw [A.joint_kernel,Subgroup.mem_inf,and_iff_right h,MonoidHom.mem_ker,
    N.action.left_eq_one,(representation A C).left_eq_one]
  rfl

theorem solvable (A : Relative N u w t) (C : Split.Cyclic A.top.ker d u) :
    Group.IsSolvable (Regular.lifted (representation A C)).left.range := by
  let _ : IsCyclic (A.cyclicGroup C) := A.cyclic C
  have : Group.IsSolvable (A.cyclicGroup C) :=
    Group.isSolvable_of_comm (isMulCommutative_iff.mp IsCyclic.isMulCommutative)
  have h : Group.IsSolvable (read A C).range := inferInstance
  apply solvable_range_via (read A C) (MonoidHom.id _) _ h
  intro g hg
  apply ((Regular.lifted (representation A C)).left_eq_one g).mpr
  intro T
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact ((representation A C).left_eq_one g).mp ((read_iff g).mp hg) (T.val x)

def subgroupList := asMembers (A.preimage C) S.gens S.generated

theorem subgroup_generated : listGroup S.subgroupList = ⊤ := asMembers_generated _ _ _

def frame : Dispatch.Frame p P where
  G := A.preimage C
  V := (representation A C).operators
  finite := Regular.finite_operators _
  π := N.π.comap (A.preimage C).subtype
  faithful := fun _ _ he => Subtype.ext (N.faithful he)
  points := N.points
  full := N.full
  gens := S.subgroupList
  generated := S.subgroup_generated
  action := Regular.lifted (representation A C)
  coords := (representation A C).opCoordinates S.subgroupList N.coords S.subgroup_generated
  solvable := solvable A C

theorem dimension : S.frame.dimension ≤ N.width ^ 2 := by
  have ht := (representation A C).opCoordinates_length S.subgroupList N.coords S.subgroup_generated
  exact (echelon_length _ _).trans
    (ht.2.le.trans ((Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans_eq (sq _).symm))

def equation : Dispatch.Affine S.frame where
  f g := (Regular.lifted (representation A C)).act g 1 - (1 : (representation A C).operators)
  cocycle g h := by
    change (Regular.lifted (representation A C)).act (g*h) 1 - 1 =
      (Regular.lifted (representation A C)).act h
        ((Regular.lifted (representation A C)).act g 1 - 1) +
          ((Regular.lifted (representation A C)).act h 1 - 1)
    erw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := 0

theorem equation_exact : S.equation.solutions = ((read A C).ker : Set (A.preimage C)) := by
  ext g
  change (Regular.lifted (representation A C)).act g 1 - 1 = 0 ↔ read A C g = 1
  erw [sub_eq_zero,read_iff (A := A) (C := C)]
  exact Set.ext_iff.mp (Regular.lifted_exact (representation A C)) g

end LiftList
end GI.Vector.Homogeneous.Relative
