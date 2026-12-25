module

public import GIReduce.LogSquared.Positions.TreeCorrectedRun

@[expose] public section

/-!
# Charge a simple power modulo its inner automorphisms to the minimum permutation degree
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive

open GI.Simple
variable {T J : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite J] (H : Subgroup (MulAut (J → T)))

def overhead (r d : ℕ) := 2 * Nat.clog 2 r + CFSG.Scale.outerPower * Nat.clog 2 d

theorem automorphisms (main : CFSG) :
    Nat.card (MulAut T) ≤ 2^(CFSG.Scale.outerPower * Nat.clog 2 (minIndex T)) * Nat.card T := by
  have ho : Nat.card (Outer T) ≤ 2^(CFSG.Scale.outerPower * Nat.clog 2 (minIndex T)) := by
    rw [mul_comm,pow_mul]
    exact (main.outer_order T _ (embeds_minIndex T)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (GI.Simple.inner T)]
  exact Nat.mul_le_mul ho (Nat.card_le_card_of_surjective _
    (MonoidHom.rangeRestrict_surjective (MulAut.conj (G := T))))

theorem power (main : CFSG) {r : ℕ} (hr : Nat.card J ≤ r^2) :
    Nat.card H ≤ 2^(overhead r (minIndex T)*Nat.card J) * (Nat.card T)^Nat.card J := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (onIndices H).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (onIndices H)).toEquiv]
  refine (Nat.mul_le_mul (Upper.permutations H hr)
    ((Upper.internal H).trans (Nat.pow_le_pow_left (automorphisms main) _))).trans_eq ?_
  rw [pow_mul 2 (overhead _ _),overhead,pow_add,mul_pow,mul_pow,mul_assoc]

end Passive

end Mixed
end GI.LogSquared.Positions
end

