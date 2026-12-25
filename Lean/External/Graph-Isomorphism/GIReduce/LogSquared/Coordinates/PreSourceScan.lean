module

public import GIReduce.LogSquared.Coordinates.BeforeSource
public import GIReduce.LogSquared.Coordinates.NativeRealized

@[expose] public section

/-!
# Search and total charge using a numerical slot bound alone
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

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)

namespace PreSource

variable [Fintype (Whole C c main (orbits C))]
    {n : ℕ} (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)

omit [Nontrivial N.V] [DecidableEq P] in
theorem of_slots (hn : slotProduct C ≤ n) : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower := by
  have hp : 0 < slotProduct C := by
    apply Finset.prod_pos
    intro i _
    exact lt_of_lt_of_le (by decide : 0 < 2) (GI.Simple.embeds_minIndex _).two_le
  refine (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right (hp.trans_le hn) ?_)
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide)
    GI.CFSG.Scale.outerPower_pos) (Nat.add_pos_left (by decide) _))

include hs in
theorem combined :
    (cut C c main a).index * 2 ^ (∑ x, (original C c main a).weight c main (orbits C) x) ≤
      cap N.action.weight n :=
  ((original C c main a).combined_before_source c main (orbits C)).trans
    (Nat.mul_le_mul_left _ hs)

include hs in
theorem searched :
    RightCosets.Output (cut C c main a)
      (representativesAt C c main a n) (generatorsAt C c main a n) ∧
    (representativesAt C c main a n).length = (cut C c main a).index ∧
    (generatorsAt C c main a n).length ≤ cap N.action.weight n *
      (2 * (N.action.weight ^ (132+widthPower) * (2*N.gens.length))) := by
  have hi : (cut C c main a).index ≤ cap N.action.weight n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (combined C c main a hs)
  have hout := RightCosets.output _ ((original C c main a).test c main (orbits C))
    ((original C c main a).test_iff c main (orbits C)) _ _ (first_top C c main a) hi
  have hs := (original C c main a).scan c main (orbits C) _ _ (first_top C c main a) hi
  exact ⟨hout,RightCosets.count _ hout.distinct hout.covers,
    hs.2.2.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (first_length C c main a)))⟩

set_option exponentiation.threshold 1024 in
include hs in
theorem price :
    (cut C c main a).index * 2^(original C c main a).scalarCharge c main (orbits C) ≤
      GI.LogSquaredBudget 1024 Row.polynomialPower (N.action.weight+n) d := by
  let m := N.action.weight
  have h := combined C c main a hs
  have hu := Cutoff.expense d m
  rw [Row.scalarCharge,pow_add,← mul_assoc]
  refine (Nat.mul_le_mul h hu).trans ?_
  have hp : cap m n ≤ (m+n+2)^(458 + sourcePower) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show m ≤ m+n+2 by omega) _)
      (Nat.pow_le_pow_left (show n ≤ m+n+2 by omega) _)
  have ht : GI.LogSquaredBudget 1024 770 m d ≤ GI.LogSquaredBudget 1024 770 (m+n) d :=
    GI.LogSquaredBudget.mono (Nat.le_add_right _ _) le_rfl
  refine (Nat.mul_le_mul hp ht).trans ?_
  unfold GI.LogSquaredBudget Row.polynomialPower
  rw [pow_add _ (458 + sourcePower)]
  exact le_of_eq (mul_left_comm _ _ _)

include hs in
theorem branch_price (t : ℕ) (ht : 0 < t) :
    (representativesAt C c main a n).length * allowance C c main a t ≤
      bulk d N.action.weight n t := by
  rw [(searched C c main a hs).2.1]
  have h := Nat.pow_le_pow_left (price C c main a hs) t
  rw [mul_pow,← pow_mul,mul_comm _ t] at h
  refine (Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' _)).trans (h.trans ?_)
  unfold bulk GI.LogSquaredBudget
  rw [mul_pow,← pow_mul,← pow_mul, mul_assoc 1024,mul_comm _ t,← mul_assoc]

end PreSource
end Native
end

end GI.LogSquared.Coordinates
