module

public import GIReduce.Bound.Solvable.Suffix
public import GIReduce.Bound.Layers.Fiber
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Span tests in a permutation quotient

A vector is a class in an elementary section, with ambient lifts for
the original spanning list. A span test takes one sifting membership
test using the chosen generators and the lower denominator. The test
descends through the quotient without selecting representatives.
-/

namespace GI.Faithful.Layer

open FiniteAlgebra GI.Service
open scoped IsMulCommutative

theorem rowSpan_group {H : Type*} [Group H] [IsMulCommutative H] {p : ℕ}
    [Fact p.Prime] [Module (ZMod p) (Additive H)] (l : List H) :
    rowSpan (ZMod p) (l.map Additive.ofMul) =
      AddSubgroup.toZModSubmodule p (Subgroup.toAddSubgroup (listGroup l)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (show x ∈ listGroup l from Subgroup.subset_closure hx)
  · let W := rowSpan (ZMod p) (l.map Additive.ofMul)
    have h : listGroup l ≤ Subgroup.toAddSubgroup.symm W.toAddSubgroup := by
      rw [listGroup,Subgroup.closure_le]
      intro x hx
      exact (show Additive.ofMul x ∈ W from
        row_mem (List.mem_map.mpr ⟨x,hx,rfl⟩))
    exact fun _ hv => h hv

namespace Slice

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def upstairs (l : List J.cover.group) := J.domain.member (l ++ B.gens)

theorem upstairs_iff (l : List J.cover.group) (g : J.cover.group) :
    B.upstairs l g ↔ B.cover.project g ∈ (listGroup l).map B.cover.project := by
  change _ ↔ g ∈ ((listGroup l).map B.cover.project).comap B.cover.project
  rw [upstairs,J.domain.member_iff,listGroup_append,B.generated,Subgroup.comap_map_eq,
    B.cover.ker_project]

def projected (l : List J.cover.group) : B.cover.denote → Bool :=
  Quotient.lift (B.upstairs l) fun a b h => by
    have he : B.cover.project a = B.cover.project b := Quotient.sound h
    rw [Bool.eq_iff_iff,B.upstairs_iff,B.upstairs_iff,he]

theorem projected_iff (l : List J.cover.group) (v : B.cover.denote) :
    B.projected l v ↔ v ∈ (listGroup l).map B.cover.project := by
  obtain ⟨g,rfl⟩ := B.cover.project_surjective v
  exact B.upstairs_iff _ _

def inRows (l : List U.group) (v : B.factor U) :=
  B.projected (l.map U.group.subtype) v.val

theorem inRows_iff (l : List U.group) (v : B.factor U) :
    B.inRows U l v ↔ v ∈ listGroup (l.map (B.image U)) := by
  rw [inRows,B.projected_iff,listGroup_map,listGroup_map]
  let M := (listGroup l).map (B.image U)
  have he : M.map (B.factor U).subtype =
      ((listGroup l).map U.group.subtype).map B.cover.project := by
    rw [show M = (listGroup l).map (B.image U) from rfl,Subgroup.map_map,Subgroup.map_map]
    rfl
  rw [← he]
  refine ⟨fun hv => ?_,fun hv => Subgroup.mem_map_of_mem _ hv⟩
  obtain ⟨u,hu,he⟩ := hv
  exact (Subtype.ext he : u = v) ▸ hu

variable (p : ℕ) [Fact p.Prime] [IsMulCommutative (B.factor U)]
    [Module (ZMod p) (Additive (B.factor U))]

def suffix : Suffix U.group (ZMod p) (Additive (B.factor U)) where
  row v := Additive.ofMul (B.image U v)
  scalars := (List.range p).map (Nat.cast : ℕ → ZMod p)
  full k := List.mem_map.mpr ⟨k.val,List.mem_range.mpr (ZMod.val_lt k),ZMod.natCast_zmod_val k⟩
  check l v := B.inRows U l v.toMul
  correct l z := by
    have he : l.map (fun x => Additive.ofMul (B.image U x)) =
        (l.map (B.image U)).map Additive.ofMul := (List.map_map).symm
    rw [he,rowSpan_group]
    exact B.inRows_iff U l z.toMul

abbrev handles := fullList U.group U.gens U.generated

theorem suffix_spans : (B.suffix U p).space U.handles = ⊤ := by
  have ht : listGroup (U.handles.map (B.image U)) = ⊤ := by
    rw [listGroup_map,handles,fullList_eq,Subgroup.map_top,MonoidHom.range_eq_top]
    exact (QuotientGroup.mk' _).subgroupMap_surjective _
  exact top_unique fun z _ => ((B.suffix U p).correct U.handles z).mp
    ((B.inRows_iff U _ _).mpr (ht.ge (Subgroup.mem_top _)))

def coordinates := (B.suffix U p).coords U.handles (B.suffix_spans U p)

theorem coordinates_length : (B.coordinates U p).gens.length = U.gens.length ∧
    (B.coordinates U p).tests.length = U.gens.length := by
  have he : U.handles.length = U.gens.length := liftList_length _ _ _
  rw [← he]
  exact (B.suffix U p).size _ _

theorem scalars_length : (B.suffix U p).scalars.length = p := by
  rw [suffix,List.length_map,List.length_range]

end Slice
end GI.Faithful.Layer
