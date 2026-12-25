module

public import GIReduce.LogSquared.Positions.TreeDualFamilies

@[expose] public section

/-!
# The outer charge for every large factor under classification alone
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

open GI.Simple GI.LogSquared.Models
variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {r w d : ℕ}

theorem uniform_price (main : CFSG) (hl : 2^(sectionBits r) < Nat.card T)
    (hw : w ≤ r) (hm : r^3 ≤ w^4) (hd : EmbedsSym d T) (hb : d ≤ 2^w) :
    Nat.card (Outer T)^r.sqrt ≤ 2^(1024*outerExponent*w) := by
  by_cases ha : Simple.NaturalAlternating T
  · rw [ha.outer_card]
    have he : 40 ≤ outerExponent := Nat.le_add_right _ _
    exact Nat.pow_le_pow_right (by decide) ((sqrt_dimension hm).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) he))))
  rcases GI.LogSquared.Models.families main ha with hc|hs
  · have hr := rank_from_order hl hw ((hc hd).trans (Nat.pow_le_pow_left hb _))
    have ho := (main.factors.outer_order T _ hd).trans (Nat.pow_le_pow_left hb _)
    refine ((Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right
      (pow_pos (pow_pos (by decide) _) _) hr)).trans ?_
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_comm w]
    exact Nat.mul_le_mul_right w ((show CFSG.Scale.outerPower * orderPower ≤ outerExponent from Nat.le_add_left _ 40).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)))
  exact large_price hl hw hd hb hs

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

