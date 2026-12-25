module

public import GITheory.Vector.Homogeneous.Split.Basic

@[expose] public section

/-!
# Grouping the isotypic components of a normal subgroup

A surjective equivariant map from the isotypic labels records an
invariant block system. Sum the primitive central idempotents above
each block. The resulting projections commute with the entire
commutant of any containing subgroup.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

open GI.FiniteAlgebra.Solvable

structure Grouping (ρ : LinearRight F G V) (B : Subgroup G) [B.Normal] (I : Type) where
  τ : RightAction G I
  label : Types.Index ρ B → I
  onto : Function.Surjective label
  equivariant : ∀ a g, label ((Types.action ρ B).act a g) = τ.act (label a) g

namespace Grouping

open scoped Classical

variable {B : Subgroup G} [B.Normal] (D : Grouping ρ B I) [Finite V]

def cut (i : I) : End F V :=
  let _ := Types.finite_index ρ B
  let _ := Fintype.ofFinite (Types.Index ρ B)
  ∑ a : Types.Index ρ B, if D.label a = i then a.val.val else 0

theorem project_cut (a : Types.Index ρ B) (i : I) (x : V) :
    a.val.val (D.cut i x) = if D.label a = i then a.val.val x else 0 := by
  let _ := Types.finite_index ρ B
  let _ := Fintype.ofFinite (Types.Index ρ B)
  unfold cut
  rw [LinearMap.sum_apply,map_sum]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split
    · exact part_fixed a ⟨x,rfl⟩
    rw [LinearMap.zero_apply,map_zero]
  intro c _ hc
  split
  · exact part_killed hc.symm (show c.val.val x ∈ part c from ⟨x,rfl⟩)
  rw [LinearMap.zero_apply,map_zero]

omit [B.Normal] in
private theorem by_label {x y : V} (h : ∀ a : Types.Index ρ B, a.val.val x = a.val.val y) :
    x = y := Types.separate (ρ := ρ) (H := B) h

theorem cut_ne (i : I) : D.cut i ≠ 0 := by
  obtain ⟨a,rfl⟩ := D.onto i
  intro hz
  apply a.property.2.2.1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have he := D.project_cut a (D.label a) x
  rw [hz,LinearMap.zero_apply,map_zero,ite_eq_left rfl] at he
  exact he.symm

omit [Finite V] in
private theorem at_move (a : Types.Index ρ B) (g : G) (x : V) :
    a.val.val (ρ.act g x) = ρ.act g (((Types.action ρ B).act a g⁻¹).val.val x) := by
  have he := Types.column_move ((Types.action ρ B).act a g⁻¹) g x
  rw [RightAction.inv_act] at he
  exact he

theorem cut_move (i : I) (g : G) (x : V) :
    D.cut (D.τ.act i g) (ρ.act g x) = ρ.act g (D.cut i x) := by
  apply by_label (ρ := ρ) (B := B)
  intro a
  rw [D.project_cut,at_move,at_move,D.project_cut,D.equivariant,RightAction.act_eq_iff,
    inv_inv]
  rw [show D.label a = D.τ.act i g ↔ D.τ.act i g = D.label a from eq_comm]
  split
  · rfl
  rw [map_zero]

theorem cut_commute (h : B ≤ K) (i : I) (T : End F V)
    (ht : T ∈ ρ.intertwiners K) (x : V) : D.cut i (T x) = T (D.cut i x) := by
  have hb : T ∈ ρ.intertwiners B :=
    (ρ.intertwines_iff _ _).mpr (fun g hg => (ρ.intertwines_iff _ _).mp ht g (h hg))
  have he (a : Types.Index ρ B) (v : V) : a.val.val (T v) = T (a.val.val v) :=
    congrArg (fun A : ρ.intertwiners B => A.val v) (a.property.2.1 ⟨T,hb⟩)
  apply by_label (ρ := ρ) (B := B)
  intro a
  rw [D.project_cut,he,he,D.project_cut]
  split
  · rfl
  rw [map_zero]

def system (h : B ≤ K) : System ρ K I where
  τ := D.τ
  cut := D.cut
  nonzero := D.cut_ne
  fixed i x := by
    apply by_label (ρ := ρ) (B := B)
    intro a
    rw [D.project_cut,D.project_cut]
    split <;> rfl
  orthogonal i j hij x := by
    apply by_label (ρ := ρ) (B := B)
    intro a
    rw [D.project_cut,D.project_cut,map_zero]
    by_cases ha : D.label a = i
    · rw [ha,ite_eq_right hij,ite_eq_left rfl]
    exact ite_eq_right ha
  separate x y he := by
    apply by_label (ρ := ρ) (B := B)
    intro a
    have ht := congrArg a.val.val (he (D.label a))
    rwa [D.project_cut,D.project_cut,ite_eq_left rfl,ite_eq_left rfl] at ht
  move := D.cut_move
  commute := D.cut_commute h

end Grouping
end GI.Vector.Homogeneous.Split
