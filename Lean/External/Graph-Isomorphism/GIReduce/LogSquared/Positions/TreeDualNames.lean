module

public import GIReduce.LogSquared.Positions.TreeDualRemoval

@[expose] public section

/-!
# The permutation charge fits the minimum inherited width
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

variable {r m k : ℕ}

theorem root_product (hr : 0 < r) (hm : r^3 ≤ m^4) :
    r.sqrt * (eighth r)^2 ≤ 4*m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  have hs : r.sqrt^2 ≤ r := by rw [sq]; exact Nat.sqrt_le _
  calc
    _ = (r.sqrt^2)^2 * (eighth r)^8 := by ring
    _ ≤ r^2 * (256*r) := Nat.mul_le_mul (Nat.pow_le_pow_left hs _) (eighth_bounds hr).2
    _ = 256*r^3 := by ring
    _ ≤ 256*m^4 := Nat.mul_le_mul_left 256 hm
    _ = _ := by ring

theorem name_cost (hr : 0 < r) (hk : k ≤ r) (hm : r^3 ≤ m^4) :
    k ^ r.sqrt ≤ 2^(32*m) := by
  have h : k ≤ 2^((eighth r)^2*8) := by
    rw [pow_mul]
    exact hk.trans ((eighth_spec r).trans (Nat.pow_le_pow_left
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans Nat.lt_two_pow_self.le) _))
  refine (Nat.pow_le_pow_left h r.sqrt).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm _ r.sqrt,← mul_assoc]
  have := root_product hr hm
  omega

theorem name_count {I : Type} [Fintype I] {w : I → ℕ} (hr : 0 < r)
    (hl : ∀ i, r^3 ≤ (w i)^4) (hw : (∑ i, w i) ≤ r) : Nat.card I ≤ r := by
  have hp : ∀ i, 1 ≤ w i := by
    intro i
    have ht := (pow_pos hr 3).trans_le (hl i)
    by_contra! hz
    simp [show w i = 0 by omega] at ht
  simpa [Nat.card_eq_fintype_card] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans hw

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

