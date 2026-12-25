module

public import GITheory.Abelian.Heavy.Descent

@[expose] public section

/-!
# A uniform stopping time

Each unequal update at least halves the order of the current subgroup.
The bound on the number of updates is independent of the operating
representation and of any choices made in the simple projection scans.
-/

namespace GI.Abelian.Heavy

open Subgroup

variable {G : Type} [Group G] (A B U : Subgroup G)

def iterate : ℕ → Subgroup G
  | 0 => U
  | i+1 => strip A B (iterate i)

instance iterate_normal [A.Normal] [B.Normal] [U.Normal] (i : ℕ) :
    (iterate A B U i).Normal := by
  induction i with
  | zero => rw [iterate]; infer_instance
  | succ i ih => rw [iterate]; infer_instance

theorem iterate_anti : Antitone (iterate A B U) :=
  antitone_nat_of_succ_le fun i => strip_le A B (iterate A B U i)

theorem iterate_le (i : ℕ) : iterate A B U i ≤ U :=
  iterate_anti A B U (Nat.zero_le i)

theorem iterate_above (h : A ≤ U) (i : ℕ) : A ≤ iterate A B U i := by
  induction i with
  | zero => exact h
  | succ i ih => exact strip_above _ _ _ ih

theorem iterate_stable [Finite G] {m : ℕ} (h : Nat.card G ≤ 2^m) :
    strip A B (iterate A B U m) = iterate A B U m := by
  apply subgroup_descent (iterate A B U) h (iterate_anti A B U) _ (m+1) (Nat.le_succ m)
  intro i hi
  exact congrArg (strip A B) hi

variable {A B U} [A.Normal] [B.Normal] [U.Normal] {C : Subgroup G} [C.Normal]

theorem iterate_eq [Finite G] {m : ℕ} (h : Nat.card G ≤ 2^m) (ha : A ≤ C)
    (hp : C ≤ ⁅C,C⁆ ⊔ A) (hc : ⁅B,C⁆ ≤ A) (hu : U = C ⊔ B) :
    iterate A B U m = C := by
  have hl (i : ℕ) : C ≤ iterate A B U i := by
    induction i with
    | zero => exact le_sup_left.trans hu.ge
    | succ i ih => exact le_strip ha hp hc ih
  exact strip_stable ha (hl m) ((iterate_le A B U m).trans hu.le) (iterate_stable A B U h)

end GI.Abelian.Heavy
