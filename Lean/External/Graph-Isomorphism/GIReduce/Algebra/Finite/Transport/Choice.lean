module

public import GIReduce.Algebra.Finite.Transport.Pieces
public import GITheory.Algebra.Finite.Scalar.Subspace

@[expose] public section

/-!
# The decomposition requested by the transport recursion

A decomposition is either a proper invariant cut, an abelian action
after a polynomial-index restriction, or a bounded-width family after
a restriction paid for by its width reduction. We prove existence here.
The last definition selects by classical choice and carries no time claim.
-/

namespace GI.FiniteAlgebra.Dispatch

open Module

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

namespace Frame

variable (N : Frame.{u,v} p P)

inductive Decision
  | cut (C : N.Cut)
  | commuting (s : List N.G) (hi : (listGroup s).index ≤ N.dimension ^ 29)
      (ha : (N.restrict s).Abelian)
  | blocks (s : List N.G) (m : ℕ) (hm : 2 ≤ m) (hi : (listGroup s).index ≤ m ^ 14)
      (B : (N.restrict s).Family (N.dimension / m))

inductive SimpleChoice
  | cut (C : N.Cut)
  | base (h : N.action.Scalar)

theorem rows_exist (U : Submodule (ZMod p) N.V) : ∃ rs, rowSpan (ZMod p) rs = U := by
  let b := Module.finBasis (ZMod p) U
  refine ⟨((List.finRange _).map b).map U.subtype,?_⟩
  rw [Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_subtype_top]

theorem list_exist (L : Subgroup N.G) : ∃ s, listGroup s = L := by
  let _ := Fintype.ofFinite L
  refine ⟨Finset.univ.toList.map L.subtype,?_⟩
  have he : listGroup (Finset.univ.toList : List L) = ⊤ := by
    apply top_unique
    exact fun g _ => Subgroup.subset_closure (by simp)
  rw [listGroup_map,he,Subgroup.map_top,Subgroup.subtype_range]

theorem cut_exists (hs : ¬ N.action.Simple) : Nonempty N.Cut := by
  unfold LinearRight.Simple at hs
  push Not at hs
  obtain ⟨U,hu,hb,ht⟩ := hs
  obtain ⟨rs,rfl⟩ := N.rows_exist U
  refine ⟨rs,?_,hb,ht⟩
  intro g
  exact Submodule.eq_of_le_of_finrank_le (hu g) (N.action.map_dimension _ g).symm.le

theorem decision_exists (hn : 0 < N.dimension) : Nonempty N.Decision := by
  have := N.dimension_pos_iff.mp hn
  by_cases hs : N.action.Simple
  · rcases N.action.simple_alternative_image N.solvable hs with ⟨L,hi,ha⟩ | ⟨m,L,W,hm,hi,hw⟩
    · obtain ⟨s,rfl⟩ := N.list_exist L
      rw [← N.dimension_eq] at hi
      exact ⟨.commuting s hi (N.restrict_abelian ha)⟩
    · obtain ⟨s,rfl⟩ := N.list_exist L
      choose rs he using fun i => N.rows_exist (W i)
      refine ⟨.blocks s m hm hi ⟨m,rs,?_,?_,?_⟩⟩
      · change (⨆ i, rowSpan (ZMod p) (rs i)) = ⊤
        exact (iSup_congr he).trans hw.1
      · intro i g
        change (rowSpan (ZMod p) (rs i)).map (N.action.act g.val) = rowSpan (ZMod p) (rs i)
        rw [he]
        exact Submodule.eq_of_le_of_finrank_le (hw.2.2 i _ g.property)
          (N.action.map_dimension _ _).symm.le
      · intro i
        change finrank (ZMod p) (rowSpan (ZMod p) (rs i)) ≤ _
        rw [he,N.dimension_eq,Nat.le_div_iff_mul_le (by omega),mul_comm]
        exact hw.2.1 i
  obtain ⟨C⟩ := N.cut_exists hs
  exact ⟨.cut C⟩

theorem simpleChoice_exists (hn : 0 < N.dimension) (ha : N.Abelian) :
    Nonempty N.SimpleChoice := by
  by_cases hs : N.action.Simple
  · exact ⟨.base ⟨N.dimension_pos_iff.mp hn,
      fun g h => ha g (Subgroup.mem_top _) h (Subgroup.mem_top _),hs⟩⟩
  obtain ⟨C⟩ := N.cut_exists hs
  exact ⟨.cut C⟩

end Frame

structure Selector (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] where
  choose : ∀ N : Frame.{u,v} p P, 0 < N.dimension → N.Decision
  abelian : ∀ N : Frame.{u,v} p P, 0 < N.dimension → N.Abelian → N.SimpleChoice

noncomputable def structural (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] :
    Selector.{u,v} p P where
  choose N hn := Classical.choice (N.decision_exists hn)
  abelian N hn ha := Classical.choice (N.simpleChoice_exists hn ha)

end GI.FiniteAlgebra.Dispatch
