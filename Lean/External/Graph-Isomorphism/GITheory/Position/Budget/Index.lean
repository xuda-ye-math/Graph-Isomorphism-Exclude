module

public import GITheory.Position.Budget.Test
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# The cost of individual tests

The index of an outer test uses only the size of the position set.
The full local group is charged at the distinguished support and
at most one extra point, even when the outer test is much larger.
-/

namespace GI.Position.BudgetTest

open WreathAction

universe v

variable {S : Type*} [Group S] {A X : Type v} [Group A]

theorem index_locks (I : Finset X) (L : X → Subgroup S)
    {m : ℕ} (hl : ∀ i ∈ I, (L i).index ≤ m) :
    (⨅ i ∈ I, L i).index ≤ m^I.card := by
  have hi := Subgroup.index_iInf_le (fun i : I => L i)
  rw [iInf_subtype] at hi
  apply hi.trans
  simpa only [Finset.card_univ, Fintype.card_coe] using
    Finset.prod_le_pow_card Finset.univ (fun i : I => (L i.val).index) m
      (fun i _ => hl i.val i.property)

variable (f : S →* Wreath A X) [Finite X]

theorem index_fixed (x : X) : (fixed f x).index ≤ Nat.card X := by
  let := MulAction.compHom X ((Wreath.projection A X).comp f)
  change (MulAction.stabilizer S x).index ≤ Nat.card X
  rw [MulAction.index_stabilizer]
  exact Set.ncard_le_card _

theorem index_idle (x : X) : (idle f x).index ≤
    Nat.card (localMap f x).range * Nat.card X := by
  rw [idle, Subgroup.index_map_subtype, Subgroup.index_ker]
  exact Nat.mul_le_mul_left _ (index_fixed f x)

theorem index_watch (J : Finset X) : (watch f J).index ≤ (Nat.card X)^J.card :=
  index_locks J (fixed f) (fun i _ => index_fixed f i)

theorem index_lock (I : Finset X) {m : ℕ} (hl : ∀ x, Nat.card (localMap f x).range ≤ m) :
    ((slots f).lock I).index ≤ (m * Nat.card X)^I.card :=
  index_locks I (idle f) (fun i _ => (index_idle f i).trans (Nat.mul_le_mul_right _ (hl i)))

theorem index_test (I U J : Finset X) {m : ℕ} (hl : ∀ x, Nat.card (localMap f x).range ≤ m) :
    (test f I U J).index ≤ (m * Nat.card X)^(I.card + U.card) * (Nat.card X)^J.card := by
  rw [pow_add, mul_assoc]
  exact Subgroup.index_inf_le.trans
    (Nat.mul_le_mul (index_lock f I hl) (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul (index_lock f U hl) (index_watch f J))))

end GI.Position.BudgetTest
