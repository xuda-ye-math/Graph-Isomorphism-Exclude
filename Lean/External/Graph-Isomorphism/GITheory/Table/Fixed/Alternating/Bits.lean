module

public import GITheory.Table.Fixed.Alternating.Locate

@[expose] public section

/-!
# Bit bounds for the numerical tests in alternating recognition

The integer comparisons use subgroup orders, factorials, the maximal
subgroup cutoff and candidate class sizes. Each of them fits a
quadratic number of bits in the two degree bounds.
-/

namespace GI.Tables.Fixed.Recognition.Bits

variable {b d m v n : ℕ}

def width (b d : ℕ) := b ^ 2 + d ^ 2 + 100 * d + 8

theorem factorial (hv : v ≤ d) : v.factorial ≤ 2 ^ (d ^ 2) := by
  apply (Nat.factorial_le hv).trans
  apply (Nat.factorial_le_pow d).trans
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _

theorem cutoff (hv : v ≤ d) : limit v < 2 ^ width b d := by
  have hf := factorial ((Nat.div_le_self v 2).trans hv)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ (97 * v)) hf)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

theorem central (hv : v ≤ d) (hm : m ≤ d ^ 3) :
    GI.Alternating.centralSize v 1 * m < 2 ^ width b d := by
  have hf := factorial ((Nat.sub_le v 3).trans hv)
  have ht := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2) (n := d)).le 3
  rw [← pow_mul] at ht
  rw [GI.Alternating.centralSize_one]
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hf (by decide : 3 ≤ 2 ^ 2)) (hm.trans ht))
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

theorem order {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Service.Domain G X) (s : List G) (hb : Fintype.card X ≤ b) :
    2 * D.order s < 2 ^ width b d := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h := card_le_degree_pow _ D.faithful
  rw [Nat.card_eq_fintype_card (α := X),← sq] at h
  rw [D.order_eq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 ((listGroup s).card_le_card_group.trans h))
  rw [← pow_succ']
  have := Nat.pow_le_pow_left hb 2
  exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

end GI.Tables.Fixed.Recognition.Bits
