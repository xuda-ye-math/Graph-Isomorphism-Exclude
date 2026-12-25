module

public import GITheory.LogSquared.Positions.UpperOrbit

@[expose] public section

/-!
# Bounding both the factor permutations and the internal automorphisms
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open GI.Simple
variable {T J : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [Finite J] [Finite T] (H : Subgroup (MulAut (J → T)))

def rate := 20282

theorem internal :
    Nat.card (onIndices H).ker ≤ Nat.card (MulAut T) ^ Nat.card J := by
  let f : (onIndices H).ker →* (J → MulAut T) := MonoidHom.pi (localAut H)
  have hi : Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    exact bot_unique fun x hx => mem_bot.mpr (local_separate H x
      fun i => congrFun (MonoidHom.mem_ker.mp hx) i)
  exact (Nat.card_le_card_of_injective f hi).trans_eq Nat.card_fun

omit [Finite T] in
theorem permutations {r : ℕ} (hr : Nat.card J ≤ r^2) :
    Nat.card (onIndices H).range ≤ (2^(2*Nat.clog 2 r))^Nat.card J := by
  refine (onIndices H).range.card_le_card_group.trans ?_
  rw [Nat.card_perm]
  apply (Nat.factorial_le_pow _).trans
  apply Nat.pow_le_pow_left
  rw [mul_comm 2,pow_mul]
  exact hr.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 2)

theorem power (main : CFSG) {r : ℕ} (hr : Nat.card J ≤ r^2) :
    Nat.card H ≤ 2^((2*Nat.clog 2 r + rate*Nat.clog 2 (Nat.card T))*Nat.card J) := by
  have h : Nat.card (MulAut T) ≤ 2^(rate*Nat.clog 2 (Nat.card T)) := by
    rw [mul_comm,pow_mul]
    exact (Enumeration.Local.automorphisms_le_power (k := rate) main.factors le_rfl).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (onIndices H).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (onIndices H)).toEquiv,
    pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul (permutations H hr) ((internal H).trans (Nat.pow_le_pow_left h _))

end Upper

end GI.LogSquared.Positions
end

