module

public import GIReduce.LogSquared.Coordinates.RowRestriction
public import GIReduce.LogSquared.Coordinates.Heavy

@[expose] public section

/-!
# Charging the simultaneous index and all three scalar parameters
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)


def polynomialPower := 458 + sourcePower + 770

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    [Fintype (Whole C c main O)]

def scalarCharge : ℕ :=
  (∑ x, R.weight c main O x) + (Cutoff.slots N.action.weight +
    Cutoff.width d N.action.weight ^ 2)

set_option exponentiation.threshold 1024 in
include S hπ in
theorem expense :
    (R.limit c main O).index * 2^R.scalarCharge c main O ≤
      GI.LogSquaredBudget 1024 polynomialPower (N.action.weight + Nat.card X) d := by
  let m := N.action.weight
  let a := Nat.card X
  let n := m+a
  have hm : m ≤ n+2 := by unfold n; omega
  have ha : a ≤ n+2 := by unfold n; omega
  have h := R.combined c main O S π hπ
  have hu := Cutoff.expense d m
  rw [scalarCharge,pow_add,← mul_assoc]
  refine (Nat.mul_le_mul h hu).trans ?_
  have hp : m^458 * a^sourcePower ≤ (n+2)^(458 + sourcePower) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_left ha _)
  have ht : GI.LogSquaredBudget 1024 770 m d ≤ GI.LogSquaredBudget 1024 770 n d :=
    GI.LogSquaredBudget.mono (Nat.le_add_right _ _) le_rfl
  refine (Nat.mul_le_mul hp ht).trans ?_
  unfold GI.LogSquaredBudget polynomialPower
  rw [pow_add _ (458 + sourcePower)]
  exact le_of_eq (mul_left_comm _ _ _)

include S hπ in
theorem expense_scaled (t : ℕ) (ht : 0 < t) :
    (R.limit c main O).index * 2^(t * R.scalarCharge c main O) ≤
      GI.LogSquaredBudget (1024*t) (polynomialPower*t) (N.action.weight + Nat.card X) d := by
  have h := Nat.pow_le_pow_left (R.expense c main O S π hπ) t
  rw [mul_pow,← pow_mul,mul_comm _ t] at h
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' _)).trans (h.trans ?_)
  unfold GI.LogSquaredBudget
  rw [mul_pow,← pow_mul,← pow_mul, mul_assoc 1024,mul_comm _ t,← mul_assoc]
end Row

end Native
end

end GI.LogSquared.Coordinates

