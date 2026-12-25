module

public import GIReduce.Bound.Ordinary.Scope

@[expose] public section

/-!
# Order estimate for the combined request

An arbitrary faithful local group of degree b has log order at most
b times the rounded logarithm of the packet size. Thus bounding the
degree, without any additional group classification, suffices here.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d : ℕ} {j : Internal d} {F : Frame j} {c : Rules} {r : Short d}

theorem log_pos (j : Internal d) : 2 ≤ Nat.clog 2 j.measure + 1 := by
  have hm := j.min_measure
  exact Nat.succ_le_succ (Nat.clog_pos (by decide) (by omega))

theorem add_bound {x y k : ℕ} {p q : Monomial}
    (h : x ≤ k * p.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1))
    (h' : y ≤ k * q.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1)) :
    x+y ≤ k * (p.plus q).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply (Nat.add_le_add h h').trans
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (log_pos j))

namespace Allowed

variable (h : F.Allowed c r)

include h in
theorem log_bits :
    Nat.clog 2 r.measure ≤ c.logs.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  have hu := c.prices.bits.log_substitute (Scales.mk d) h.bits
  rw [Rules.logs,Monomial.eval,pow_one]
  exact (Nat.le_succ _).trans hu

include h in
theorem local_order :
    r.baseLog ≤ F.scale * c.localOrder.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  rw [Rules.localOrder, Monomial.product_eval,← Nat.mul_assoc]
  apply r.base_log_le.trans
  apply Nat.mul_le_mul _ h.log_bits
  exact (Nat.le_succ _).trans (h.degree.trans (Nat.mul_le_mul_right _
    (by unfold scale; omega)))

include h in
theorem packet :
    r.topLog + r.baseLog + r.q ≤
      F.scale * c.packet.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply add_bound (add_bound h.top h.local_order)
  simp only [Monomial.eval,pow_one,pow_zero,Nat.mul_one]
  exact r.short.trans ((Nat.le_add_right d 2).trans
    ((Scales.mk d).degree_le_P.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

include h in
theorem combined :
    r.internal.logOrder + 1 ≤
      F.scale * c.order.eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) := by
  apply add_bound
  · apply r.internal_log_le.trans
    rw [Monomial.product_eval,
      show (Monomial.mk 1 0).eval (Scales.mk d).P (Nat.clog 2 j.measure + 1) =
        (Scales.mk d).P from by simp [Monomial.eval],
      Nat.mul_left_comm F.scale]
    exact Nat.mul_le_mul (r.short.trans ((Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P))
      h.packet
  · simp only [Monomial.eval,pow_zero,Nat.mul_one]
    exact Nat.succ_pos _

end Allowed
end GI.Faithful.Ordinary.Frame
