module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Radical.Linear

@[expose] public section

/-!
# The invisible subgroup of a relative homogeneous task

First restrict to the measured list of top-kernel generators. The
denoted kernel is faithful on the vector space. Therefore the full
linear kernel in this restriction gives exactly the hidden subgroup
of the original task, without any cyclicity assumption.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Terminal

variable {p d u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

def compactRoots := N.domain.reduce A.roots

theorem compactRoots_eq : listGroup A.compactRoots = A.output.ker :=
  (N.domain.reduce_eq _).trans A.kernel

theorem compactRoots_bound : A.compactRoots.length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

def denominator : List N.G :=
  N.domain.reduce ((Radical.Linear.kernel (N.restrict A.compactRoots)).map
    (listGroup A.compactRoots).subtype)

theorem denominator_bound : A.denominator.length ≤ Fintype.card P ^ 2 :=
  N.domain.reduce_bound _

theorem denominator_eq : listGroup A.denominator = A.denote.ker := by
  let H := listGroup A.compactRoots
  let l : List H := Radical.Linear.kernel (N.restrict A.compactRoots)
  have hl : listGroup l = N.action.left.ker.subgroupOf H :=
    Radical.Linear.exact_kernel (N.restrict A.compactRoots)
  rw [denominator,N.domain.reduce_eq]
  change listGroup (l.map H.subtype) = _
  rw [listGroup_map,hl,A.joint_kernel]
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨A.compactRoots_eq.le x.property,hx⟩
  intro hg
  exact ⟨⟨g,A.compactRoots_eq.ge hg.1⟩,hg.2,rfl⟩

end GI.Vector.Homogeneous.Relative
