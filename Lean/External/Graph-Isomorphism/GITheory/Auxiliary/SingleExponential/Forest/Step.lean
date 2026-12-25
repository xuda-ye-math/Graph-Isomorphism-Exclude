module

public import GITheory.Auxiliary.SingleExponential.Forest.Bank

@[expose] public section

/-!
# Paid normalization steps and free supplied cuts

A step can insert vertices, shrink the group, or do both. The estimate
uses the actual relative index. Composing paid steps keeps the relative
index of the endpoints. Interleaving supplied cuts retains the product of
the charged indices alone, bounded by the initial reserve.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Step (T : Tree X) (H : Subgroup (Perm X)) (U : Tree X)
    (K : Subgroup (Perm X)) : Prop extends T.Refines H U K where
  valid : K ≤ U.aut
  charge : K.relIndex H * 2 ^ U.bank K ≤ 2 ^ T.bank H

inductive Path (T : Tree X) (H : Subgroup (Perm X)) :
    Tree X → Subgroup (Perm X) → ℕ → Prop
  | start (ha : H ≤ T.aut) : Path T H T H 1
  | paid {U V : Tree X} {K L : Subgroup (Perm X)} {m : ℕ} :
      Path T H U K m → Step U K V L → Path T H V L (L.relIndex K * m)
  | cut {U : Tree X} {K L : Subgroup (Perm X)} {m : ℕ} :
      Path T H U K m → L ≤ K → Path T H U L m

variable {T U V : Tree X} {H K L : Subgroup (Perm X)} {m : ℕ}

theorem Refines.step (h : T.Refines H U K) (ha : K ≤ U.aut)
    (hi : K.relIndex H ≤ 2^m) (hp : U.bank K + m ≤ T.bank H) : T.Step H U K := by
  refine ⟨h,ha,(Nat.mul_le_mul_right _ hi).trans ?_⟩
  rw [← pow_add,add_comm]
  exact Nat.pow_le_pow_right (by decide) hp

theorem Refines.relabel (h : T.Refines H U H) (ha : H ≤ U.aut) : T.Step H U H :=
  h.step ha (m := 0) (by simp) h.mono

theorem Step.trans (h : T.Step H U K) (h' : U.Step K V L) : T.Step H V L := by
  refine ⟨h.toRefines.trans h'.toRefines,h'.valid,?_⟩
  rw [← Subgroup.relIndex_mul_relIndex L K H h'.group h.group,mul_comm (L.relIndex K),mul_assoc]
  exact (Nat.mul_le_mul_left _ h'.charge).trans h.charge

theorem Path.reserve (p : T.Path H U K m) : K ≤ U.aut ∧ m * 2 ^ U.bank K ≤ 2 ^ T.bank H := by
  induction p with
  | start ha => exact ⟨ha,by simp⟩
  | paid _ h ih =>
    refine ⟨h.valid,?_⟩
    rw [mul_comm (Subgroup.relIndex _ _),mul_assoc]
    exact (Nat.mul_le_mul_left _ h.charge).trans ih.2
  | cut _ h ih =>
    exact ⟨h.trans ih.1,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Refines.cut _ h).mono)).trans ih.2⟩

theorem Path.bound (p : T.Path H U K m) : m ≤ 2^(242 * Fintype.card X) :=
  (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (p.reserve.2.trans (Nat.pow_le_pow_right (by decide) (T.cap H)))

end GI.Auxiliary.SingleExponential.Forest.Tree
