module

public import GIReduce.Bound.Ordinary.Cut
public import GIReduce.Bound.Ordinary.Internalize

@[expose] public section

/-!
# Permitted external requests of an ordinary reduction

A single reduction uses short wreath products. The top and local
degree allowances use the initial frame, so the second invocation
has no access to a quantity from the first. The index estimate is
required only when the initial top is trivial.
-/

namespace GI.Faithful

open GI.Bound

namespace Short

variable {d : ℕ} (r : Short d)

noncomputable def topLog := Nat.clog 2 (Nat.card r.J.cover.denote)

noncomputable def baseLog := Nat.clog 2 (Nat.card r.B.group)

theorem base_log_le : r.baseLog ≤ r.B.degree * Nat.clog 2 r.measure := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,pow_mul]
  have hb : r.B.degree ≤ r.measure :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans r.local_le)
  apply (Subgroup.card_le_card_group _).trans
  rw [Nat.card_perm, Nat.card_fin]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
    (hb.trans (Nat.le_pow_clog (by decide) _)) _)

theorem internal_log_le :
    r.internal.logOrder ≤ r.q * (r.topLog + r.baseLog + r.q) := by
  apply Nat.clog_le_of_le_pow
  apply r.internal_card.trans
  rw [Combined,Wreath.card,Nat.card_prod,Nat.card_fin,
    Nat.mul_comm r.q, pow_mul,pow_add,pow_add,mul_pow,mul_pow]
  have hj := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card r.J.cover.denote)
  have hb := Nat.le_pow_clog (by decide : 1 < 2) (Nat.card r.B.group)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hj _) (Nat.pow_le_pow_left hb _))
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

end Short

namespace Ordinary

structure Rules where
  prices : Prices
  ambient : Monomial
  base : Monomial
  index : ℕ

namespace Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

noncomputable def scale := F.topLog + F.maxLog + 1

structure Allowed (c : Rules) (r : Short d) : Prop where
  bits : r.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure
  top : r.topLog ≤ F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  degree : r.B.degree + 1 ≤ (F.maxLog + 1) *
    c.base.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)
  index : F.topLog = 0 → r.J.logIndex ≤ (d + 2 + Nat.clog 2 j.measure)^c.index

abbrev Request (c : Rules) := {r : Short d // F.Allowed c r}

end Frame

namespace Rules

variable (c : Rules)

def logs : Monomial := ⟨c.prices.bits.param + c.prices.bits.size + 1,1⟩

def localOrder := c.base.product c.logs

def packet := (c.ambient.plus c.localOrder).plus ⟨1,0⟩

def order := ((Monomial.mk 1 0).product c.packet).plus ⟨0,0⟩

end Rules

end Ordinary
end GI.Faithful
