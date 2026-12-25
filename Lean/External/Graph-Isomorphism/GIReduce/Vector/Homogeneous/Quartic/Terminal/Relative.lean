module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Price
public import GIReduce.Vector.Homogeneous.Quartic.System.Decision
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Vector

@[expose] public section

/-!
# The invisible part of a relative homogeneous action

The top and the linear action together detect exactly the denoted
group. The supporting permutation can have a strictly smaller kernel.
A cyclic subgroup certificate specifies a subgroup of the top kernel.
Its full preimage lives in the original permutation group.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.FiniteAlgebra GI.FiniteAlgebra.Transport

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

theorem joint_kernel : A.denote.ker = A.output.ker ⊓ N.action.left.ker := by
  ext g
  rw [Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.mem_ker,
    A.reads,N.action.left_eq_one]
  constructor
  · intro h
    refine ⟨by rw [h,map_one],fun x => ?_⟩
    rw [← A.acts,h,A.linear.act_one]
  rintro ⟨ht,hl⟩
  let k : A.top.ker := ⟨A.denote g,MonoidHom.mem_ker.mpr ht⟩
  have hk : A.linear.left (A.denote g) = 1 :=
    (A.linear.left_eq_one _).mpr fun x => (A.acts g x).trans (hl x)
  have he : k = 1 := A.faithful (hk.trans (map_one (A.linear.left.comp A.top.ker.subtype)).symm)
  exact congrArg Subtype.val he

theorem invisible_roots : A.denote.ker ≤ listGroup A.roots :=
  A.kernel.symm ▸ A.joint_kernel.le.trans inf_le_left

variable (C : Split.Cyclic A.top.ker d u)

def cyclicGroup := C.D.map A.top.ker.subtype

def preimage := (A.cyclicGroup C).comap A.denote

theorem cyclic : IsCyclic (A.cyclicGroup C) :=
  let _ := C.cyclic
  isCyclic_of_surjective _ (A.top.ker.subtype.subgroupMap_surjective C.D)

theorem preimage_inside : A.preimage C ≤ listGroup A.roots := by
  rw [A.kernel]
  intro g hg
  obtain ⟨y,_,hy⟩ := hg
  rw [MonoidHom.mem_ker,A.reads,← hy]
  exact y.property

theorem preimage_invisible : A.denote.ker ≤ A.preimage C := A.denote.ker_le_comap _

theorem preimage_image : (A.preimage C).map A.denote = A.cyclicGroup C :=
  Subgroup.map_comap_eq_self_of_surjective A.onto _

variable [DecidableEq P]

def presentation (N : GI.Vector.Affine.Frame.{0,0} p P d) :
    Numbered (d + Fintype.card P) (Fintype.card P) N.G where
  action := N.numbered.toPerm
  injective := N.numberedDomain.faithful
  gens := N.gens
  generated := N.generated
  classBound := GammaHat.of_injective _ N.numberedDomain.faithful
    (GammaHat.perm (by simp))

def hint (l b : List N.G) (hl : listGroup l = A.preimage C) (hb : listGroup b = A.denote.ker) :
    Terminal.Hint d (presentation N) A.denote where
  onto := A.onto
  bounded := A.bounded
  relations := b
  invisible := hb
  lifts := l
  normal := by rw [listGroup_map,hl,A.preimage_image]; exact C.normal
  cyclic := by rw [listGroup_map,hl,A.preimage_image]; exact A.cyclic C

theorem hint_index (l b : List N.G) (hl : listGroup l = A.preimage C)
    (hb : listGroup b = A.denote.ker) :
    (A.hint C l b hl hb).top.logIndex = Nat.clog 2 (A.cyclicGroup C).index := by
  rw [Terminal.Hint.index,hint,listGroup_map,hl,A.preimage_image]

end GI.Vector.Homogeneous.Relative
