module

public import GIReduce.Bound.Ordinary.Elementary.Permit

@[expose] public section

/-!
# Reusing the existing matching budget for a smaller packet

The support of projected perfect matching already pays for the
generator lists and row counts of every small affine table. There
is no increase in the auxiliary, order or degree allowances.
-/

namespace GI.Faithful.Ordinary.Elementary.Available

open GI.Bound GI.Tables

variable {d a b : ℕ} {j : Internal d} {c q : Rules} {r : Rates}

private theorem packet_le (a : ℕ) :
    (Matching.packet extent).param ≤ (Matching.packet (Matching.extent a)).param ∧
      (Matching.packet extent).size ≤ (Matching.packet (Matching.extent a)).size := by
  simp only [Matching.packet,extent,Matching.extent,Matching.spread,
    Monomial.substitute,Monomial.plus]
  omega

theorem fromKit (s : Matching.Kit c q r j a b) : Matching.Support q r extent j := by
  obtain ⟨hp,hl⟩ := packet_le a
  have hm := (by decide : 1 ≤ 16).trans j.min_measure
  constructor
  · apply le_trans _ s.extra.support.bits
    rw [Matching.bits,Matching.bits,Matching.packet_eval,Matching.packet_eval,
      Monomial.substitute_eval,Monomial.substitute_eval]
    apply Nat.pow_le_pow_left
    apply Monomial.mono_size
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Scales.mk d).P_pos hp) (Nat.pow_le_pow_right hm hl)
  · apply le_trans _ s.extra.support.degree
    simp only [Matching.base,Matching.logs,Monomial.substitute,Monomial.plus,Monomial.eval]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (Scales.mk d).P_pos
    exact max_le_max (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.add_le_add hp hl) _)) _) le_rfl

end GI.Faithful.Ordinary.Elementary.Available
