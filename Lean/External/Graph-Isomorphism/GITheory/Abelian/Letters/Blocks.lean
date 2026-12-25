module

public import GITheory.Abelian.Letters.Signs
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Disjoint reversible blocks

Differences are multiplied in the operator ring itself. Choice of order
is immaterial. The reversing units need not commute with one another.
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

structure Blocks (J R : Type*) [Ring R] where
  a : J → Rˣ
  u : J → Rˣ
  pairwise : ∀ i j, Commute (a i : R) (a j : R)
  disjoint : ∀ i j, i ≠ j → Commute (a i : R) (u j : R)
  reverse : ∀ i, (a i : R) * (u i : R) = (u i : R) * (↑(a i)⁻¹ : R)

namespace Blocks

variable {J : Type*} (B : Blocks J R)

def diff (i : J) := (B.a i : R)^2 - 1

theorem diff_commute (i j : J) : Commute (B.a i : R) (B.diff j) :=
  ((B.pairwise i j).pow_right 2).sub_right (Commute.one_right _)

theorem pairwise_diff (i j : J) : Commute (B.diff i) (B.diff j) :=
  ((B.diff_commute i j).pow_left 2).sub_left (Commute.one_left _)

def op (s : Finset J) :=
  s.noncommProd B.diff (fun i _ j _ _ => B.pairwise_diff i j)

theorem op_empty : B.op ∅ = 1 := Finset.noncommProd_empty _ _

theorem op_insert [DecidableEq J] (s : Finset J) (i : J) (hi : i ∉ s) :
    B.op (insert i s) = B.diff i * B.op s :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

theorem commute_op (i : J) (s : Finset J) : Commute (B.a i : R) (B.op s) :=
  Finset.noncommProd_induction _ _ _ (Commute (B.a i : R))
    (fun _ _ h k => h.mul_right k) (Commute.one_right _) (fun j _ => B.diff_commute i j)

structure Maximal (s : Finset J) : Prop where
  nonzero : B.op s ≠ 0
  saturated : ∀ i : J, i ∉ s → B.diff i * B.op s = 0

theorem exists_maximal [Fintype J] [Nontrivial R] : ∃ s, B.Maximal s := by
  classical
  let T := Finset.univ.filter (fun s : Finset J => B.op s ≠ 0)
  have he : (∅ : Finset J) ∈ T := by simp [T,B.op_empty]
  obtain ⟨s,hs,hm⟩ := T.exists_max_image Finset.card ⟨∅,he⟩
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  intro i hi
  rw [← B.op_insert s i hi]
  by_contra hn
  have hk := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  rw [Finset.card_insert_of_notMem hi] at hk
  exact Nat.not_succ_le_self _ hk

theorem marked_op [DecidableEq J] {s : Finset J} (hs : B.Maximal s) (i : J) :
    Marked (B.a i) (B.op s) (if i ∈ s then .plain else .idle) := by
  split
  · rename_i hi
    refine ⟨⟨B.op (s.erase i),?_⟩,B.commute_op _ _⟩
    simpa only [Finset.insert_erase hi,diff] using B.op_insert (s.erase i) i (Finset.notMem_erase _ _)
  · rename_i hi
    refine ⟨?_,B.commute_op _ _⟩
    have h := hs.saturated i hi
    rwa [diff,sub_mul,one_mul,sub_eq_zero] at h

end Blocks
end GI.Abelian.Letters
