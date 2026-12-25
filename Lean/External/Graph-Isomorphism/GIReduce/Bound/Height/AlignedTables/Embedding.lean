module

public import GIReduce.Bound.Height.AlignedTables.Recovery

@[expose] public section

/-!
# Comparing a common row with one of its original rows

A subgroup of the simultaneous independent covers maps faithfully
into each original cover. The row embedding is induced on intrinsic
factors by agreement on the underlying points.
-/

namespace GI.Faithful.Linked.Projection

open Function GI.Height.Alignment

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

theorem rows_equal (i : I) (g h : P.read.ker) :
    Copies.rows P g i = Copies.rows P h i ↔
      ∀ x, P.owner x = i → P.value g.val x = P.value h.val x := by
  rw [← P.patch_eq,← (Copies.patch P i).injective.eq_iff,Copies.patch_rows,Copies.patch_rows]
  exact Subtype.ext_iff

theorem coordinates_equal (i : I) (g h : P.top.ker) :
    P.original.coordinate i g = P.original.coordinate i h ↔
      ∀ x, P.owner x = i → P.points g.val x = P.points h.val x := by
  exact (Copies.prior P g i ▸ Copies.prior P h i ▸ P.rows_equal i (P.prior g) (P.prior h))

theorem coordinate_one (i : I) (g : P.top.ker) :
    P.original.coordinate i g = 1 ↔ ∀ x, P.owner x = i → P.points g.val x = x := by
  have h := P.coordinates_equal i g 1
  erw [map_one,Subgroup.coe_one,map_one] at h
  exact h

end GI.Faithful.Linked.Projection

namespace GI.Faithful.Linked.Presented.Common

open Function GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (C : x.Common) (A : x.Side)

def Inside : Prop := ∀ g : C.group, g.val.val ∈ A.projection.hull

namespace Inside

variable {C A} (h : C.Inside A)

def inclusion : C.group →* A.projection.hull :=
  (x.P.hull.subtype.comp C.group.subtype).codRestrict _ h

theorem read (g : C.group) : A.projection.read (h.inclusion g) = C.read g := rfl

theorem points (g : C.group) :
    A.projection.value (h.inclusion g) = C.projection.points g := rfl

def homogeneous : C.projection.top.ker →* A.projection.read.ker :=
  (h.inclusion.comp C.projection.top.ker.subtype).codRestrict _ fun g =>
    congrArg Subtype.val (MonoidHom.mem_ker.mp g.property)

noncomputable def reading (i : Fin k) : C.projection.top.ker →* A.presented.Source i :=
  (Pi.evalMonoidHom A.projection.original.Factor i).comp
    ((Copies.rows A.projection).comp h.homogeneous)

theorem kernel (i : Fin k) :
    (h.reading i).ker = C.projection.original.null i := by
  ext g
  rw [MonoidHom.mem_ker]
  have he := A.projection.rows_equal i (h.homogeneous g) 1
  rw [map_one,Subgroup.coe_one,map_one] at he
  change Copies.rows A.projection (h.homogeneous g) i = 1 ↔ _
  rw [show (1 : ∀ j, A.projection.original.Factor j) i = 1 from rfl] at he
  erw [he,← C.projection.coordinate_one i g]
  exact QuotientGroup.eq_one_iff _

noncomputable def embed (i : Fin k) : C.presented.Source i →* A.presented.Source i :=
  QuotientGroup.lift (C.projection.original.null i) (h.reading i) (h.kernel i).ge

theorem embed_apply (i : Fin k) (g : C.projection.top.ker) :
    h.embed i (C.projection.original.coordinate i g) =
      Copies.rows A.projection (h.homogeneous g) i := rfl

theorem injective (i : Fin k) : Injective (h.embed i) := by
  intro a b he
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (C.projection.original.null i) a
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (C.projection.original.null i) b
  exact (C.projection.coordinates_equal i g u).mpr
    ((A.projection.rows_equal i (h.homogeneous g) (h.homogeneous u)).mp he)

end Inside
end GI.Faithful.Linked.Presented.Common
