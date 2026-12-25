module

public import GITheory.Group.Primitive.Quartic.Simple
public import GITheory.Group.Semisimple.Power

@[expose] public section

/-!
# Automorphism groups of simple powers

Separate the permutation of the factors from the automorphisms of the
individual factors. When a simple power acts faithfully and transitively
on `b` points, the number of factors is at most the binary logarithm
of `b`. Each contribution can then be expressed as a power of `b`.
-/

namespace GI.Quartic

open Simple

/-- The kernel of the permutation action on the factors embeds in the
product of their automorphism groups. -/
theorem power_subgroup_order {T I : Type*} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] (P : Subgroup (MulAut (I → T))) :
    Nat.card P ≤ (Nat.card I).factorial * Nat.card (MulAut T) ^ Nat.card I := by
  have hi : Function.Injective (MonoidHom.pi (localAut P)) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact Subgroup.mem_bot.mpr
      (local_separate P x (fun i => congrFun (MonoidHom.mem_ker.mp hx) i))
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (onIndices P).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (onIndices P)).toEquiv]
  apply Nat.mul_le_mul
  · simpa only [Nat.card_perm] using (onIndices P).range.card_le_card_group
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective _ hi

/-- Charge the local automorphisms to the embedding degree and the
permutation of the factors to the ambient degree. -/
theorem power_automorphisms {T I : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] (P : Subgroup (MulAut (I → T)))
    {b d n : ℕ} (hd : EmbedsSym d T) (hw : 2 ^ Nat.card I ≤ b) (hb : b ≤ n) :
    Nat.card P ≤ b ^ (9409 * d^2 + Nat.log 2 n) := by
  have hpos : 0 < b := (Nat.pow_pos (by decide)).trans_le hw
  have hwidth := Nat.le_log_of_pow_le (by decide : 1 < 2) (hw.trans hb)
  refine (power_subgroup_order P).trans ?_
  rw [pow_add,mul_comm (Nat.card I).factorial]
  apply Nat.mul_le_mul
  · refine (Nat.pow_le_pow_left (simple_automorphisms hd) _).trans ?_
    rw [← pow_mul,mul_comm (9409 * d^2),pow_mul]
    exact Nat.pow_le_pow_left hw _
  refine (Nat.factorial_le_pow _).trans ?_
  exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans hw) _).trans
    (Nat.pow_le_pow_right hpos hwidth)

end GI.Quartic
