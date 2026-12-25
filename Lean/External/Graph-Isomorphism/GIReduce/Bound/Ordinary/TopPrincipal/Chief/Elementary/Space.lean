module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Basic
public import GIReduce.Bound.Solvable.Space

@[expose] public section

/-!
# Coordinates on the elementary interval from the original action

The scalar field has order at most the cover degree. Each span test is
one membership test upstairs, using the generators of the denominator.
-/

namespace GI.Vector.Affine.Frame.Chief.Elementary

open GI.Service GI.ChiefStep GI.FiniteAlgebra GI.Faithful.Layer
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode} (e : Elementary N B)

abbrev M := sectionGroup B.group e.upper.group
abbrev V := Additive e.M

scoped instance normal : e.M.Normal := section_normal
scoped instance abelian : IsMulCommutative e.M := e.comm
scoped instance primeFact : Fact e.q.Prime := ⟨e.prime⟩
scoped instance vector : Module (ZMod e.q) e.V :=
  AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,e.powers]
    rfl)

abbrev proj := QuotientGroup.mk' B.group
abbrev image := (QuotientGroup.mk' B.group).subgroupMap e.upper.group
abbrev handles := fullList e.upper.group e.upper.gens e.upper.generated

variable [DecidableEq P]

def upstairs (N : Frame.{0,0} p P d) (B : N.NormalNode) (l : List N.G) :=
  N.domain.member (l ++ B.gens)

theorem upstairs_iff (l : List N.G) (g : N.G) :
    upstairs N B l g ↔ proj (B := B) g ∈ (listGroup l).map (proj (B := B)) := by
  change _ ↔ g ∈ ((listGroup l).map (proj (B := B))).comap (proj (B := B))
  rw [upstairs,N.domain.member_iff,listGroup_append,B.generated,Subgroup.comap_map_eq,
    QuotientGroup.ker_mk']

def projected (N : Frame.{0,0} p P d) (B : N.NormalNode) (l : List N.G) :
    N.G ⧸ B.group → Bool :=
  Quotient.lift (upstairs N B l) fun a b h => by
    have he : proj (B := B) a = proj (B := B) b := Quotient.sound h
    rw [Bool.eq_iff_iff,upstairs_iff,upstairs_iff,he]

theorem projected_iff (l : List N.G) (v : N.G ⧸ B.group) :
    projected N B l v ↔ v ∈ (listGroup l).map (proj (B := B)) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective B.group v
  exact upstairs_iff _ _

def inRows (l : List e.upper.group) (v : e.M) :=
  projected N B (l.map e.upper.group.subtype) v.val

theorem inRows_iff (l : List e.upper.group) (v : e.M) :
    e.inRows l v ↔ v ∈ listGroup (l.map e.image) := by
  rw [inRows,projected_iff,listGroup_map,listGroup_map]
  let D := (listGroup l).map e.image
  have he : D.map e.M.subtype =
      ((listGroup l).map e.upper.group.subtype).map (proj (B := B)) := by
    rw [show D = (listGroup l).map e.image from rfl,Subgroup.map_map,Subgroup.map_map]
    rfl
  rw [← he]
  refine ⟨fun hv => ?_,fun hv => Subgroup.mem_map_of_mem _ hv⟩
  obtain ⟨u,hu,he⟩ := hv
  exact (Subtype.ext he : u = v) ▸ hu

def suffix : Suffix e.upper.group (ZMod e.q) e.V where
  row v := Additive.ofMul (e.image v)
  scalars := (List.range e.q).map (Nat.cast : ℕ → ZMod e.q)
  full k := List.mem_map.mpr ⟨k.val,List.mem_range.mpr (ZMod.val_lt k),ZMod.natCast_zmod_val k⟩
  check l v := e.inRows l v.toMul
  correct l z := by
    have he : l.map (fun x => Additive.ofMul (e.image x)) =
        (l.map e.image).map Additive.ofMul := (List.map_map).symm
    rw [he,rowSpan_group]
    exact e.inRows_iff l z.toMul

theorem spans : e.suffix.space e.handles = ⊤ := by
  have ht : listGroup (e.handles.map e.image) = ⊤ := by
    rw [listGroup_map,handles,fullList_eq,Subgroup.map_top,MonoidHom.range_eq_top]
    exact (QuotientGroup.mk' _).subgroupMap_surjective _
  exact top_unique fun z _ => (e.suffix.correct _ _).mp
    ((e.inRows_iff _ _).mpr (ht.ge (Subgroup.mem_top _)))

def coordinates := e.suffix.coords e.handles e.spans

theorem sizes : e.coordinates.gens.length = e.upper.gens.length ∧
    e.coordinates.tests.length = e.upper.gens.length := by
  have he : e.handles.length = e.upper.gens.length := liftList_length _ _ _
  rw [← he]
  exact e.suffix.size _ _

end GI.Vector.Affine.Frame.Chief.Elementary
