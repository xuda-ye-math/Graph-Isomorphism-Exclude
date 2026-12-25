module

public import GITheory.Table.Label.Local

@[expose] public section

/-!
# Disjoint union of marked layers

Both the point set and the cluster set are numbered by concatenation.
The active sets and actions need not have the same sizes or types.
-/

namespace GI.Tables.Label

structure Marking (H : Type) [Group H] where
  n : ℕ
  m : ℕ
  points : RightAction H (Fin n)
  parents : RightAction H (Fin m)
  layer : Layer points parents
  active : Finset (Fin n)

namespace Marking

variable {H : Type} [Group H]

def empty (H : Type) [Group H] : Marking H where
  n := 0
  m := 0
  points := RightAction.ofPerm 1
  parents := RightAction.ofPerm 1
  layer := ⟨id,fun i => ⟨i,rfl⟩,fun _ _ => rfl⟩
  active := ∅

namespace Join

variable {n m : ℕ} (ρ : RightAction H (Fin n)) (τ : RightAction H (Fin m))

def action : RightAction H (Fin (n + m)) where
  act y g := finSumFinEquiv ((ρ.sum τ).act (finSumFinEquiv.symm y) g)
  act_one y := by rw [RightAction.act_one,finSumFinEquiv.apply_symm_apply]
  act_mul y g h := by rw [finSumFinEquiv.symm_apply_apply,RightAction.act_mul]

abbrev left (m : ℕ) (i : Fin n) : Fin (n + m) := finSumFinEquiv (.inl i)
abbrev right (n : ℕ) (j : Fin m) : Fin (n + m) := finSumFinEquiv (.inr j)

theorem left_injective (m : ℕ) : Function.Injective (left (n := n) m) :=
  finSumFinEquiv.injective.comp Sum.inl_injective

theorem right_injective (n : ℕ) : Function.Injective (right (m := m) n) :=
  finSumFinEquiv.injective.comp Sum.inr_injective

theorem separate (i : Fin n) (j : Fin m) : left m i ≠ right n j :=
  fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)

theorem cases (y : Fin (n + m)) : (∃ i, y = left m i) ∨ ∃ j, y = right n j := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective y
  cases i with
  | inl i => exact Or.inl ⟨i,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

theorem act_left (i : Fin n) (g : H) :
    (action ρ τ).act (left m i) g = left m (ρ.act i g) := by
  simp only [action,left,finSumFinEquiv.symm_apply_apply,RightAction.sum_inl]

theorem act_right (i : Fin m) (g : H) :
    (action ρ τ).act (right n i) g = right n (τ.act i g) := by
  simp only [action,right,finSumFinEquiv.symm_apply_apply,RightAction.sum_inr]

variable (A B : Marking H)

def parent (y : Fin (A.n + B.n)) : Fin (A.m + B.m) :=
  finSumFinEquiv (Sum.map A.layer.parent B.layer.parent (finSumFinEquiv.symm y))

theorem parent_left (x : Fin A.n) : parent A B (left B.n x) = left B.m (A.layer.parent x) := by
  simp only [parent,left,finSumFinEquiv.symm_apply_apply,Sum.map_inl]

theorem parent_right (x : Fin B.n) : parent A B (right A.n x) = right A.m (B.layer.parent x) := by
  simp only [parent,right,finSumFinEquiv.symm_apply_apply,Sum.map_inr]

def layer : Layer (action A.points B.points) (action A.parents B.parents) where
  parent := parent A B
  covers y := by
    rcases cases y with ⟨i,rfl⟩|⟨i,rfl⟩
    · obtain ⟨x,rfl⟩ := A.layer.covers i
      exact ⟨_,parent_left A B x⟩
    · obtain ⟨x,rfl⟩ := B.layer.covers i
      exact ⟨_,parent_right A B x⟩
  respects y g := by
    rcases cases y with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [act_left,parent_left,parent_left,act_left,A.layer.respects]
    · rw [act_right,parent_right,parent_right,act_right,B.layer.respects]

end Join

open Join

variable (A B : Marking H)

def join : Marking H where
  n := A.n + B.n
  m := A.m + B.m
  points := action A.points B.points
  parents := action A.parents B.parents
  layer := Join.layer A B
  active := (A.active.disjSum B.active).map finSumFinEquiv.toEmbedding

theorem mem_left (x : Fin A.n) : left B.n x ∈ (A.join B).active ↔ x ∈ A.active := by
    refine (Finset.mem_map_equiv (f := finSumFinEquiv)).trans ?_
    rw [left,finSumFinEquiv.symm_apply_apply,Finset.inl_mem_disjSum]

theorem mem_right (x : Fin B.n) : right A.n x ∈ (A.join B).active ↔ x ∈ B.active := by
    refine (Finset.mem_map_equiv (f := finSumFinEquiv)).trans ?_
    rw [right,finSumFinEquiv.symm_apply_apply,Finset.inr_mem_disjSum]

theorem active_count : (A.join B).active.card = A.active.card + B.active.card := by
  rw [join,Finset.card_map,Finset.card_disjSum]

theorem stable {L : Subgroup H} (ha : Preserves A.points L A.active)
    (hb : Preserves B.points L B.active) : Preserves (A.join B).points L (A.join B).active := by
  apply preserves_of_act
  intro g hg y hy
  rcases Join.cases y with ⟨x,rfl⟩|⟨x,rfl⟩
  · change (action A.points B.points).act _ _ ∈ _
    rw [act_left,mem_left]
    exact ha.act_mem ((mem_left _ _ _).mp hy) hg
  change (action A.points B.points).act _ _ ∈ _
  rw [act_right,mem_right]
  exact hb.act_mem ((mem_right _ _ _).mp hy) hg

abbrev fixed := A.points.atPoints A.active

theorem split (g : H) (h : g ∈ (A.join B).fixed) : g ∈ A.fixed ∧ g ∈ B.fixed := by
  have he := (RightAction.mem_atPoints _ _ _).mp h
  constructor
  · apply (RightAction.mem_atPoints _ _ _).mpr
    intro i hi
    apply left_injective B.n
    rw [← act_left A.points B.points]
    exact he _ ((mem_left _ _ _).mpr hi)
  apply (RightAction.mem_atPoints _ _ _).mpr
  intro i hi
  apply right_injective A.n
  rw [← act_right A.points B.points]
  exact he _ ((mem_right _ _ _).mpr hi)

end Marking

end GI.Tables.Label
