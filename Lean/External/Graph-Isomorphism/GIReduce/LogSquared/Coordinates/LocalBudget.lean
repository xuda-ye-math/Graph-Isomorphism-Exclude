module

public import GIReduce.LogSquared.Coordinates.NativeResidual
public import GITheory.Abelian.Heavy.Normalizer.Residual
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# The cost of a whole slot at its minimum permutation degree
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Simple GI.LogSquared.Models

namespace LocalBudget

def exponent := GI.CFSG.Scale.outerPower + orderPower + 32

theorem vector {q m μ : ℕ} (hq : 1 < q) (hv : q^m ≤ μ^16) :
    2^(m*Nat.clog 2 q) ≤ μ^32 := by
  rw [mul_comm m, pow_mul]
  have h : 2 ^ Nat.clog 2 q ≤ q^2 :=
    (GI.Binary.pow_clog_le hq).trans (by rw [pow_two]; exact Nat.mul_le_mul_right q hq)
  apply (Nat.pow_le_pow_left h m).trans
  rw [← pow_mul,mul_comm 2,pow_mul,show 32 = 16*2 by rfl,pow_mul μ]
  exact Nat.pow_le_pow_left hv _

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (J : Subgroup (MulAut T)) (main : GI.CFSG.Factors)

include main in
theorem cheap (hc : Nat.card T ≤ minIndex T ^ orderPower) :
    (⊥ : Subgroup J).index * 2^1 ≤ minIndex T ^ exponent := by
  have ht : 2 ≤ minIndex T := (embeds_minIndex T).two_le
  have hj := J.card_le_card_group
  rw [GI.Abelian.Heavy.Normalizer.automorphism_order] at hj
  rw [Subgroup.index_bot,exponent,pow_add,pow_add]
  exact Nat.mul_le_mul (hj.trans (Nat.mul_le_mul
    (main.outer_order T _ (embeds_minIndex T)) hc))
    ((Nat.pow_le_pow_left ht 1).trans (Nat.pow_le_pow_right (by omega) (by decide)))

def inners (h : inner T ≤ J) : Subgroup J :=
  (toInner (MonoidHom.id T) h).range

include main in
theorem defining (h : inner T ≤ J) {q m : ℕ}
    (hq : 1 < q) (hv : q^m ≤ minIndex T ^ 16) :
    (inners J h).index * 2^(m*Nat.clog 2 q) ≤ minIndex T ^ exponent := by
  have ht : 2 ≤ minIndex T := (embeds_minIndex T).two_le
  rw [exponent,pow_add]
  refine Nat.mul_le_mul ?_ (vector hq hv)
  exact (toInner_index (MonoidHom.id T) h (fun a => ⟨a,rfl⟩)).trans
    ((main.outer_order T _ (embeds_minIndex T)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))

end LocalBudget
end

end GI.LogSquared.Coordinates

