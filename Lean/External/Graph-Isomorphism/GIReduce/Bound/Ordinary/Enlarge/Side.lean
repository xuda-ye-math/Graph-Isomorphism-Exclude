module

public import GIReduce.Bound.Ordinary.Enlarge.Step

@[expose] public section

/-!
# Restricting a row presentation to one aligned side

Both sides of an aligned intersection are subgroups of the same
ambient group and project onto the same top. The local image of
a side is a subgroup of the ambient row image. Its intrinsic
quotient implementation has exactly this isomorphism type.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

structure Side where
  group : Subgroup G
  generators : List G
  generated : listGroup generators = group
  onto : Function.Surjective (x.P.top.comp group.subtype)

abbrev Local (i : Fin k) := (x.P.cut i).range

abbrev localMap (i : Fin k) : x.P.top.ker →* x.Local i := (x.P.cut i).rangeRestrict

theorem local_onto (i : Fin k) : Function.Surjective (x.localMap i) :=
  (x.P.cut i).rangeRestrict_surjective

end GI.Faithful.Linked.Presented

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A : x.Side)

def projection : Projection A.group Q (Fin k) (Fin n) where
  top := x.P.top.comp A.group.subtype
  onto := A.onto
  rows := x.P.rows
  points := x.P.points.comp A.group.subtype
  owner := x.P.owner
  moves g := x.P.moves g.val

theorem image_sub : A.projection.points.range ≤ x.P.points.range := by
  rintro _ ⟨g,rfl⟩
  exact ⟨g.val,rfl⟩

def presented : Presented d m s k n A.group Q where
  projection := A.projection
  cover := x.cover.comp A.group.subtype
  faithful := x.faithful.comp A.group.subtype_injective
  generators := fullList _ _ A.generated
  generated := fullList_eq _ _ _
  numbered := x.numbered
  bounded := GammaHat.of_injective (Subgroup.inclusion A.image_sub) (Subgroup.inclusion_injective _)
    x.bounded

theorem size : A.presented.generators.length = A.generators.length := by
  simp only [presented,fullList,liftList_length]

def includeKernel : A.projection.top.ker →* x.P.top.ker :=
  (A.group.subtype.comp A.projection.top.ker.subtype).codRestrict _ fun g => g.property

theorem include_range : A.includeKernel.range = A.group.subgroupOf x.P.top.ker := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact u.val.property
  intro h
  exact ⟨⟨⟨g.val,h⟩,g.property⟩,rfl⟩

variable (i : Fin k)

def atRow := (x.localMap i).comp A.includeKernel

abbrev row := (A.atRow i).range

theorem row_eq : A.row i = (A.group.subgroupOf x.P.top.ker).map (x.localMap i) := by
  rw [row,atRow,MonoidHom.range_comp,A.include_range]

theorem local_ker : (A.atRow i).ker = A.presented.P.original.null i := by
  ext g
  constructor
  · intro hg
    have he : x.P.cut i (A.includeKernel g) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
    refine ⟨g.property,fun t ht => (A.projection.fixed_iff _ _).mpr ?_⟩
    exact (x.P.cut_inside i (A.includeKernel g) ht).symm.trans
      (Equiv.Perm.ext_iff.mp he t)
  intro hg
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change x.P.cut i (A.includeKernel g) = 1
  apply Equiv.ext
  intro t
  by_cases ht : x.P.owner t = i
  · rw [x.P.cut_inside i _ ht]
    exact (A.projection.fixed_iff _ _).mp (hg.2 _ ht)
  exact x.P.cut_outside i _ ht

noncomputable def kernelEquiv {H T : Type} [Group H] [Group T]
    (p : H →* T) (N : Subgroup H) [N.Normal] (h : p.ker = N) : (H ⧸ N) ≃* p.range :=
  (QuotientGroup.quotientMulEquivOfEq h.symm).trans (QuotientGroup.quotientKerEquivRange p)

noncomputable def identify : A.presented.Source i ≃* A.row i :=
  @kernelEquiv A.projection.original.top.ker (x.Local i) _ _
    (A.atRow i) (A.projection.original.null i) (A.projection.original.null_normal i)
    (A.local_ker i)

end GI.Faithful.Linked.Presented.Side
