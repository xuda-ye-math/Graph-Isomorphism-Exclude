module

public import GIReduce.LogSquared.Coordinates.CoprimeLeaf

@[expose] public section

/-!
# The index and light comparison together, before the permutation estimate

The exponent contains the position widths and the position count only.
The caller may bound the original slots via dimensions instead of a source.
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


theorem slots_power (m : ℕ) : 2 ^ Cutoff.slots m ≤ (m+2)^258 := by
  have h : 2 ^ Nat.clog 2 (m+2) ≤ (m+2)^2 :=
    (GI.Binary.pow_clog_le (by omega)).trans (by nlinarith)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Cutoff.slots_upper m)).trans ?_
  rw [mul_comm 129,pow_mul,show 258 = 2*129 by rfl,pow_mul (m+2)]
  exact Nat.pow_le_pow_left h _

private theorem collect (m a b x : ℕ) (ha : a ≤ (m+2)^458 * x) (hb : b ≤ (m+2)^258) :
    a * b ≤ (m+2)^716 * x := by
  rw [show 716 = 458+258 by rfl,pow_add]
  exact (Nat.mul_le_mul ha hb).trans_eq (mul_right_comm _ _ _)

variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm) [Fintype (Whole C c main O)]
    (R : Row C)

def lightCharge := (∑ x, R.weight c main O x) + Cutoff.slots N.action.weight

set_option exponentiation.threshold 1024 in
theorem light_cost :
    (R.limit c main O).index * 2^lightCharge C c main O R ≤
      (N.action.weight+2)^716 * slotProduct C ^ LocalBudget.exponent := by
  rw [lightCharge,pow_add,← mul_assoc]
  exact collect _ _ _ _ ((R.combined_before_source c main O).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _))) (slots_power _)

theorem light_cost_by_dimension {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)
    (t : ℕ) (ht : 0 < t) :
    (R.limit c main O).index * 2^(t * lightCharge C c main O R) ≤
      (N.action.weight+2)^(716*t) * δ^((2*k)*LocalBudget.exponent*t) := by
  have h := (light_cost C c main O R).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (slotProduct_le C e hd hi) _))
  have ht' := Nat.pow_le_pow_left h t
  rw [mul_pow,← pow_mul,mul_comm _ t,mul_pow,← pow_mul,← pow_mul,← pow_mul,← mul_assoc (2*k)] at ht'
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' _)).trans ht'

end Native
end

end GI.LogSquared.Coordinates
