module

public import GIReduce.LogSquared.Positions.TreeDualQuadratic
public import GITheory.LogSquared.Models.Families

@[expose] public section

/-!
# Charge a classical outer group using the degree of any faithful action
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

noncomputable def outerExponent : ℕ := 40 + CFSG.Scale.outerPower * orderPower

theorem rank_from_order {a h : ℕ} (hl : 2^(sectionBits r) < a)
    (hw : w ≤ r) (ht : a ≤ (2^w)^h) : r.sqrt ≤ h := by
  rw [← pow_mul] at ht
  exact sqrt_dimension (column_power (((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_le ht)).trans_le (Nat.mul_le_mul_right h hw)))

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
set_option exponentiation.threshold 1024 in
theorem model_price {F : Type} [Field F] [Finite F] {m : ℕ}
    (hl : 2^(sectionBits r) < Nat.card T) (hw : w ≤ r)
    (hd : EmbedsSym d T) (hb : d ≤ 2^w) (s : Sizes T F m)
    (ho : Nat.card (Outer T) ≤ Nat.card F ^ 40)
    (ht : Nat.card T ≤ Nat.card F ^ (m*m)) :
    Nat.card (Outer T)^r.sqrt ≤ 2^(1024*outerExponent*w) := by
  have hv := (s.vectors hd).trans (Nat.pow_le_pow_left hb _)
  rw [pow_mul] at ht
  have hm := rank_from_order (h := 16*m) hl hw
    (by rw [pow_mul]; exact ht.trans (Nat.pow_le_pow_left hv _))
  refine ((Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right
    (pow_pos Nat.card_pos _) hm)).trans ?_
  rw [← pow_mul,show 40*(16*m) = m*(16*40) by ring,pow_mul]
  refine (Nat.pow_le_pow_left hv _).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he : 40 ≤ outerExponent := Nat.le_add_right _ _
  exact (show w * (16 * (16*40)) = 256*40*w by ring).le.trans
    (Nat.mul_le_mul_right w (Nat.mul_le_mul (by decide) he))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

