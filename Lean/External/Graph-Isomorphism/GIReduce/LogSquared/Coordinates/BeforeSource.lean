module

public import GIReduce.LogSquared.Coordinates.RowExpense

@[expose] public section

/-!
# Coordinate charges before a permutation source is supplied

The product counts every original moving slot, with multiplicity. No
permutation representation of a source of the module is used here.
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open GI.Simple
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Vector.Source

variable {B : Type} [Group B] (f : B →* N.G)

def slotProduct : ℕ := ∏ x : C.activeSlots, minIndex (C.movingType x)

theorem allowed_cost_before_source [Fintype (Whole C c main O)] :
    (allowed C c main O f).index *
      2^(∑ x : Whole C c main O, localWeight C O (localKind C c main O x)) ≤
      slotProduct C ^ LocalBudget.exponent := by
  apply (Nat.mul_le_mul_right _ (TransitionIndex.index_bound
    ((wholeMotion C c main O).restrict f) (localLimit C O))).trans
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, slotProduct, ← Finset.prod_pow]
  refine Finset.prod_le_prod_of_injOn₀ Subtype.val Subtype.val_injective.injOn
    (Finset.subset_univ _) (fun x _ => rep_cost C c main O x)
    (fun _ _ => Nat.zero_le _) ?_
  intro x _ _
  have ht : 2 ≤ minIndex (C.movingType x) := (embeds_minIndex _).two_le
  exact Nat.one_le_pow _ _ (show 0 < minIndex (C.movingType x) by omega)

namespace Row

variable {C} (R : Row C) [Fintype (Whole C c main O)]

theorem combined_before_source :
    (R.limit c main O).index * 2 ^ (∑ x, R.weight c main O x) ≤
      N.action.weight ^ 458 * slotProduct C ^ LocalBudget.exponent := by
  have hm := R.branch_bound
  have ha := allowed_cost_before_source C c main O R.projection
  rw [limit,Subgroup.index_map_subtype,R.total_weight,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul hm ha)
  exact le_of_eq (by ac_rfl)

private theorem shuffle (a b c d : ℕ) : a * b * (c * d) = c * (a * d) * b := by
  ac_rfl

set_option exponentiation.threshold 2048 in
theorem expense_before_source :
    (R.limit c main O).index * 2^R.scalarCharge c main O ≤
      GI.LogSquaredBudget 1024 (458 + 770) N.action.weight d *
        slotProduct C ^ LocalBudget.exponent := by
  rw [scalarCharge,pow_add,← mul_assoc]
  refine (Nat.mul_le_mul (R.combined_before_source c main O)
    (Cutoff.expense d N.action.weight)).trans ?_
  have hm := Nat.pow_le_pow_left (Nat.le_add_right N.action.weight 2) 458
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)).trans ?_
  unfold GI.LogSquaredBudget
  rw [pow_add _ 458]
  exact le_of_eq (shuffle _ _ _ _)

theorem expense_before_source_scaled (t : ℕ) (ht : 0 < t) :
    (R.limit c main O).index * 2^(t * R.scalarCharge c main O) ≤
      GI.LogSquaredBudget (1024*t) ((458+770)*t) N.action.weight d *
        slotProduct C ^ (LocalBudget.exponent * t) := by
  have h := Nat.pow_le_pow_left (R.expense_before_source c main O) t
  rw [mul_pow,← pow_mul,mul_comm _ t] at h
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' _)).trans (h.trans ?_)
  unfold GI.LogSquaredBudget
  rw [mul_pow, mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_assoc 1024,mul_comm _ t,← mul_assoc]
end Row

end Native
end

end GI.LogSquared.Coordinates


