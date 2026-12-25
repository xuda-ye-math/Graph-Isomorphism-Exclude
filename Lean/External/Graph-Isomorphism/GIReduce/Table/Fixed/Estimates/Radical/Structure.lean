module

public import GIReduce.Table.Fixed.Estimates.Radical.Iteration
public import GITheory.Group.Affine.Radical
public import GITheory.Group.Semisimple.Columns

@[expose] public section

/-!
# Correctness and size of the computed radical decomposition

Every solvable normal subgroup centralizes every chosen nonabelian
chief factor. At termination their common centralizer is the base,
so this base is the solvable radical. On an affine primitive image it
has polynomial order and the chosen columns have logarithmic total
width. These statements do not use any order or generation hypothesis.
-/

namespace GI.Tables.Fixed.Radical

open GI.ChiefStep

variable {d k a : ℕ} {x : ImageTask d k}

namespace State

variable (s : State x a) (F : First x) (h : IsMulCommutative F.U)

theorem faithful (x : ImageTask d k) : Function.Injective (RightAction.ofPerm x.P.subtype).toPerm := by
  rw [RightAction.toPerm_ofPerm]
  exact x.P.subtype_injective

include h in
theorem small : Nat.card s.base.group ≤ x.b ^ 14 := by
  have hu := x.primitive.affine_solvable (faithful x) F.minimal.nontrivial s.base.group
  rwa [Nat.card_fin] at hu

theorem commutes (i j : Fin s.columns.length) (hne : i ≠ j) :
    sectionGroup s.base.group (s.columns.get i).upper.group ≤
      Subgroup.centralizer (sectionGroup s.base.group (s.columns.get j).upper.group :
        Set (x.P ⧸ s.base.group)) := by
  have hc := List.pairwise_iff_get.mp s.commute
  rcases lt_or_gt_of_ne hne with h|h
  · exact Subgroup.map_le_iff_le_comap.mpr (hc i j h)
  exact Subgroup.le_centralizer_iff.mp (Subgroup.map_le_iff_le_comap.mpr (hc j i h))

include h in
theorem width : (s.columns.map Column.count).sum ≤ 13 * Nat.clog 2 x.b := by
  obtain ⟨p,hp,hb⟩ := x.primitive.affine_capped (faithful x) F.minimal.nontrivial
  rw [Nat.card_fin] at hb
  have hl := hb.lift _ (QuotientGroup.mk'_surjective s.base.group)
  rw [← List.ofFn_get s.columns,List.map_ofFn,List.sum_ofFn]
  exact hl.columns hp (fun i => sectionGroup s.base.group (s.columns.get i).upper.group)
    _ (fun i j => s.commutes i j) (fun i => (s.columns.get i).power)

end State

namespace Done

variable (z : Done x a)

theorem largest (K : Subgroup x.P) [K.Normal] [Group.IsSolvable K] : K ≤ z.base.group := by
  intro g hg
  apply z.finished
  apply (z.exact g).mpr
  intro c _
  have hl := c.step.chief.le_condition K
  rw [condition,ite_eq_right c.step.nonabelian] at hl
  exact hl hg

theorem quotient : RadicalFree (x.P ⧸ z.base.group) :=
  RadicalFree.quotient _ fun K _ _ => z.largest K

theorem separate (g : x.P) :
    g ∈ z.base.group ↔ ∀ c ∈ z.columns, g ∈ c.space.action.toPerm.ker := by
  rw [le_antisymm z.toState.above z.finished, z.exact]
  exact forall_congr' fun c => forall_congr' fun _ => by rw [c.space.exact]

end Done

end GI.Tables.Fixed.Radical
